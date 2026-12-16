module

public import Shukta.DigitFiltration.PrimePowerDigitShears

/-! Proves span invariance of constant-mass filtrations, characterizes shear compatibility, and constructs basis-independent residue submodule and dual kernel lifts with isometric comparison maps. -/

section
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
end
end
end

section
section
@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations.CoordinateShears
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem sum_pairings_le_plane_pairing u : ∑ v ∈ C, conePairing u (z v) ≤ conePairing u (realPlaceFourierKernel p C z s) := by
  simpa [cone_pairing_comm u, realPlaceFourierKernel] using
    sum_pairing_le_projective_conv p (C.map (primePointEmbedding p)) (fun w ↦ z (Function.invFun (primePointEmbedding p) w)) (primePointEmbedding p s) u
open Classical Finset in
/-- Inserting a compatible shift at a single node adds it to the projective convolution. -/
theorem plane_convolution_shift {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ C, MetricCone.FlatLocus n n' (z v)) {a} (ha : a ∈ C) :
    realPlaceFourierKernel p C (fun v ↦ if v = a then z v ⊞₂ n else z v) s = realPlaceFourierKernel p C z s ⊞₂ n := by
  have e := projective_conv_box_smul_common p (C.map (primePointEmbedding p)) (fun w ↦ z (Function.invFun (primePointEmbedding p) w)) (primePointEmbedding p s) hn
    (by simpa using fun v hv ↦ hn.is_split_along_iff_flat_locus.2 (hk v hv)) fun w ↦ if w = primePointEmbedding p a then 1 else 0
  simp [ha] at e
  exact (projective_conv_congr_nodes p _ _ _ _ (forall_mem_map.2 fun v _ ↦ by aesop)).trans e
open Filter

variable {W : PrimeFiberFilteredSystem p} {j : ℕ} {g g' : PrimePowerFinitaryAut p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

/-- The shear compatibility condition is equivalent to finite support off odd coordinates, even block compatibility, and invariance after adjoining the odd model. -/
theorem shear_compatible_iff_explicit : IsShearCompatible d g β u ↔ HasSupportOffOddCoordinates p j u ∧
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))) (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) u ∧
    ∀ σ, IsPrimePowerRangeShear p j d σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂ assembledFiltration W oddIndexEmbedding g β :=
  .and .rfl (.and (partition_and_support_complement_opposite _).is_split_along_iff_flat_locus .rfl)

theorem exists_common_support_off_odd {τ} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, HasSupportOffOddCoordinates p j (z i)) :
    ∃ I, (∀ i ∈ s, IsFixedOffCoordinates I (z i)) ∧ ∀ l, digitCoordinate (p ^ (j + 1)) (oddIndexEmbedding l) ∉ I := by
  classical
  choose! I hI hO using h
  exact ⟨s.biUnion I, fun i hi ↦ (hI i hi).mono (Finset.subset_biUnion_of_mem I hi), by aesop⟩

open Finset in
omit [Fact p.Prime] in
theorem eventually_aut_and_coeffs_supported (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧ β.support ⊆ range d :=
  (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and ((eventually_ge_atTop _).mono
    fun _ hd ↦ β.support.subset_range_sup_succ.trans (range_subset_range.2 hd))

open Finset in
theorem shear_compatible_smul_basis_change (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ range d) (hg' : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g' d)
    (hu : IsShearCompatible d g β u) :
    IsShearCompatible d (g' * g) β (asymptoticSlope _ evenIndexEmbedding g' • u) := by
  have q := two_le_residue_prime p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := shear_compatible_iff_explicit.1 hu
  have hB := finitary_renaming_on_prefix_support evenIndexEmbedding q hg'
  have key : asymptoticSlope _ evenIndexEmbedding g' • u ⊞₂ assembledFiltration W oddIndexEmbedding (g' * g) β =
      (asymptoticSlope _ evenIndexEmbedding g' * asymptoticSlope _ oddIndexEmbedding g') • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) := by
    rw [mul_smul, smul_box_eq, basis_renaming_fixes_away hI hO g', smul_signed_basis_filtration, smul_box_eq,
      basis_renaming_fixes_away (signed_basis_filtration_supported (DigitFrameOperations.mul_aut_supported_in_range hg' hg) hβ)
        (fun l ↦ disjoint_left.1 (even_odd_coordinate_ranges_disjoint _ d) (mem_coordinate_range_iff.2 ⟨l, l.lt_succ_self, rfl⟩)) g']
  obtain ⟨e1, e2⟩ := rename_preserves_coordinate_opposites (W := W) hB
  refine shear_compatible_iff_explicit.2 ⟨⟨I ∪ prefixDigitCoordinates _ evenIndexEmbedding d,
    (hI.mono subset_union_left).renaming (hB.mono subset_union_right), fun l ↦ by simp [hO, odd_coord_not_mem_even_range]⟩, ?_, fun σ hσ ↦ ?_⟩
  · show conePairing _ _ + conePairing _ _ = 0
    rw [← e1, ← e2, pairing_smul_eq, pairing_smul_eq]
    simpa
  · rw [key, ← mul_smul, (prime_power_range_shear_iff.1 hσ).shear_commutes_with_diag_basis_change q hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem shear_compatible_of_even_support (h : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) u)
    (fix : ∀ σ, IsPrimePowerRangeShear p j d σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂ assembledFiltration W oddIndexEmbedding g β) :
    IsShearCompatible d g β u :=
  ⟨⟨_, h, odd_coord_not_mem_even_range d⟩, h.pairwise_split, fix⟩

open Finset Finsupp in
/-- Pairing a shear compatible filtration with the even basis sum is at most the sum of its signed coefficients times the common mass. -/
theorem shear_pairing_le_coefficient_mass {x : PrimePowerFiltration W (j + 1)} {m : ℝ} (hx : IsConstantMassDigitFiltration x m) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d)
    (hβ : β.support ⊆ range d) (hu : IsShearCompatible d g β u) :
    conePairing (V evenIndexEmbedding x 1 (range d)) u ≤ (β.sum fun _ b ↦ b) * m := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := hu
  obtain ⟨σ, hσ⟩ := exists_coordinate_shear (two_le_residue_prime p j) (range d)
  have hE := hx.is_equivariant_replication_family
  have hT := signed_basis_filtration_supported (W := W) (ι := oddIndexEmbedding) hg hβ
  have hS := basis_range_filtration_sum_supported (ι := oddIndexEmbedding) hE.eqv hg
  have a := basis_sum_eq_identity_of_supported_aut (ι := oddIndexEmbedding) hx hg ▸ shear_even_sum_box_full_eq_odd hx hσ
  have c := pairing_smul_eq σ (V evenIndexEmbedding x 1 (range d)) (u ⊞₂ assembledFiltration W oddIndexEmbedding g β)
  rw [hs σ (prime_power_range_shear_iff.2 hσ)] at c
  linarith [pairing_sum_le_pairing_box (V evenIndexEmbedding x 1 (range d)) u (assembledFiltration W oddIndexEmbedding g β),
    pairing_eq_zero_of_disjoint_support (even_odd_coordinate_ranges_disjoint d d) (basis_filtration_sum_nonnegative hE)
      (basis_range_filtration_sum_supported hE.eqv (DigitFrameOperations.identity_aut_supported_in_range d)) hT,
    (pairing_sum_le_pairing_box (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) _ _).trans_eq (congrArg (conePairing _) a),
    (partition_and_support_complement_opposite _).pairing_sum_le_pairing_box (fun t ↦ away_subspace_compatible_support_pair (hS.complCoordPartition (even_odd_coordinate_ranges_disjoint d d) t))
      ((partition_and_support_complement_opposite _).is_split_along_box hp fun t ↦ away_subspace_compatible_support_pair (hT.complCoordPartition (even_odd_coordinate_ranges_disjoint d d) t)),
    (signed_basis_has_sum_pairing_model oddIndexEmbedding g β).pairing_sum_le_pairing_box (mem_basis_compatible_of_away hI hO g)
      (basis_filtration_sum_mem_compatible (s := range d) hE.eqv),
    pairing_eq_zero_of_disjoint_support (initial_coordinate_supports_disjoint hO d).symm (basis_filtration_sum_nonnegative hE) hS hI,
    basis_sum_pairing_signed_model (g := g) (ι := oddIndexEmbedding) hx hβ,
    cone_pairing_comm (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) (σ • V evenIndexEmbedding x 1 (range d)),
    cone_pairing_comm (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) (V oddIndexEmbedding x g (range d))]

open Finset in
/-- Convolution combines shear compatible filtrations by adding coefficients, and pairing equality is preserved when both factors attain it. -/
theorem shear_compatible_box (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u') : IsShearCompatible d g (β + β') (u ⊞₂ u') := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := hu
  obtain ⟨⟨I', hI', hO'⟩, hp', hs'⟩ := hu'
  refine ⟨⟨I ∪ I', (fixed_off_is_closed_cone _).1.box _ (hI.mono subset_union_left) _
    (hI'.mono subset_union_right), fun l ↦ by simp [hO, hO']⟩, (partition_and_support_complement_opposite _).is_split_along_box hp hp', fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_add, ← (signed_basis_has_sum_pairing_model oddIndexEmbedding g β).box_interchange_of_pairing_representers basis_compatible_set_is_cone
    (signed_basis_has_sum_pairing_model oddIndexEmbedding g β') (mem_basis_compatible_of_away hI hO g) (mem_basis_compatible_of_away hI' hO' g), smul_box_eq, hs σ hσ, hs' σ hσ]

theorem shear_compatible_nnreal_smul (hu : IsShearCompatible d g β u) (c : ℝ≥0) : IsShearCompatible d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := hu
  refine ⟨⟨I, (fixed_off_is_closed_cone I).1.smul c _ hI, hO⟩, (partition_and_support_complement_opposite _).is_split_along_smul hp c, fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_smul, ← smul_box_distrib, smul_comm, hs σ hσ]

theorem shear_compatible_finite_average {z : ℕ → W.M.F} {N} (off : ∀ i, HasSupportOffOddCoordinates p j (z i))
    (hz : ∀ i ≤ N, IsShearCompatible d g β (z i)) :
    IsShearCompatible d g β (localSubspaceOrderHom z N) := by
  obtain ⟨I, hI, hO⟩ := exists_common_support_off_odd (s := Finset.Iic N) fun i _ ↦ off i
  have H := (uniform_barycenter_properties z N).2.2.2
  refine shear_compatible_iff_explicit.2 ⟨⟨I, H _ ((fixed_off_is_closed_cone I).1.is_nonempty_closed_geodesic_convex (fixed_off_is_closed_cone I).2)
    fun i hi ↦ hI i (Finset.mem_Iic.2 hi), hO⟩,
    H _ (closed_geodesic_convex_flat_locus (partition_and_support_complement_opposite _)) fun i hi ↦ (shear_compatible_iff_explicit.1 (hz i hi)).2.1, fun σ hσ ↦ ?_⟩
  rw [(signed_basis_has_sum_pairing_model oddIndexEmbedding g β).barycenter_box_representing_vector (fun i ↦ (off i).elim fun _ h ↦ mem_basis_compatible_of_away h.1 h.2 g)]
  exact (uniform_barycenter_properties _ N).2.2.2 _ ((common_fixed_set_is_closed_cone {σ}).1.is_nonempty_closed_geodesic_convex (common_fixed_set_is_closed_cone _).2)
    (fun i hi ↦ by simpa using (hz i hi).2.2 σ hσ) σ rfl

open Finset in
/-- Projective convolution preserves shear compatibility with coefficient vector equal to the sum of the participating coefficient vectors. -/
theorem shear_compatible_plane_convolution {C} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsShearCompatible d g (β v) (z v)) (s) : IsShearCompatible d g (∑ v ∈ C, β v) (realPlaceFourierKernel p C z s) := by
  classical
  obtain ⟨I, hI, hO⟩ := exists_common_support_off_odd fun v hv ↦ (hz v hv).1
  have hm := signed_basis_has_sum_pairing_model (W := W) oddIndexEmbedding g
  have hQ v (hv : v ∈ C) := mem_basis_compatible_of_away (hI v hv) hO g
  have key : ∀ T ⊆ C, realPlaceFourierKernel p C (fun v ↦ if v ∈ T then z v ⊞₂ assembledFiltration W oddIndexEmbedding g (β v) else z v) s =
      realPlaceFourierKernel p C z s ⊞₂ assembledFiltration W oddIndexEmbedding g (∑ v ∈ T, β v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [signed_basis_filtration_zero]
    | insert a T ha ih =>
      intro hT
      obtain ⟨_, o, k⟩ := (hm (β a)).exists_extension_with_compatible_pair
      rw [sum_insert ha, add_comm, signed_basis_filtration_add, ← FlatLocus.box_assoc_on_compatible_points o
        (ProjectiveDigit.fiber_compatible_of_entries _ _ o fun v hv ↦ k _ (hQ v hv)) (k _ (hm _).mem),
        ← ih ((subset_insert a T).trans hT), ← plane_convolution_shift o (fun v hv ↦ k _ ?_) (hT (mem_insert_self a T))]
      · exact ProjectiveDigit.fiber_congr_on_finset _ _ fun v _ ↦ by aesop
      split_ifs
      exacts [basis_compatible_set_is_cone.box _ (hQ v hv) _ (hm _).mem, hQ v hv]
  refine shear_compatible_iff_explicit.2 ⟨⟨I, fun σ I' hσ hd ↦ (smul_fiber_eq_fiber_smul σ C z s).trans (ProjectiveDigit.fiber_congr_on_finset _ _ fun v hv ↦ hI v hv σ I' hσ hd), hO⟩,
    ProjectiveDigit.fiber_compatible_of_entries _ _ (partition_and_support_complement_opposite _) fun v hv ↦ (shear_compatible_iff_explicit.1 (hz v hv)).2.1, fun σ hσ ↦ ?_⟩
  rw [← key C subset_rfl, smul_fiber_eq_fiber_smul]
  exact ProjectiveDigit.fiber_congr_on_finset _ _ fun v hv ↦ by simpa [hv] using (hz v hv).2.2 σ hσ

theorem shear_compatible_zero_of_off_residue (h : HasSupportOffResidueCoordinates p j u) : IsShearCompatible d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine ⟨⟨I, hI, fun l ↦ hO _⟩, fun t ↦ away_subspace_compatible_support_pair (hI.complCoordPartition (initial_coordinate_supports_disjoint (fun l ↦ hO _) d).symm t), fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_zero, box_zero_right]
  exact hI σ _ hσ.1 (Finset.disjoint_union_right.2 ⟨initial_coordinate_supports_disjoint (fun l ↦ hO _) d, initial_coordinate_supports_disjoint (fun l ↦ hO _) d⟩)

theorem shear_compatible_single_coordinate (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {i} (hi : i < d) {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E ↦ ϱ • kernelPartitionFiltration W E) : IsShearCompatible d g (Finsupp.single i ϱ) (x (transformedBasisCoordinate evenIndexEmbedding g i)) := by
  have hs := hg.2 i hi
  have hE := transformed_basis_coordinate_uniform evenIndexEmbedding g i
  refine shear_compatible_of_even_support (IsFixedOverVariable.fixed_off_of_depends_on (fun σ hσ ↦ by rw [hx σ _ hE, hσ]) (digit_linear_form_depends_on_prefix _ hs)) fun σ hσ ↦ ?_
  rw [signed_basis_single_nonnegative, smul_box_eq, hx σ _ hE, smul_comm, smul_partitionFiltration σ (transformed_basis_coordinate_uniform oddIndexEmbedding g i).1,
    (prime_power_range_shear_iff.1 hσ).shear_even_vector_eval hs, (prime_power_range_shear_iff.1 hσ).shear_odd_vector_eval_eq_self hs]
  exact hle _ _ (locally_uniform_pair_iff.2 ⟨hE, transformed_basis_coordinate_uniform _ g i, indep_of_disjoint_coordinate_support (digit_linear_form_depends_on_prefix _ hs)
    (digit_linear_form_depends_on_prefix _ hs) (even_odd_coordinate_ranges_disjoint d d)⟩)

open DigitBlock Finset in
theorem signed_basis_model_shear_compatible (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ Finset.range d) : IsShearCompatible d g β
    (assembledFiltration W evenIndexEmbedding g β) := by
  set c := ∑ l ∈ range d, |β l|
  have split : β = ∑ l ∈ range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      (c.toNNReal : ℝ) • ∑ l ∈ range d, Finsupp.single l (-1) := by
    ext l
    have := single_le_sum (f := fun l ↦ |β l|) (fun _ _ ↦ abs_nonneg _) (s := range d) (a := l)
    simp [Finsupp.single_apply, subset_iff] at *
    grind
  rw [split, signed_basis_filtration_add, signed_basis_filtration_smul, (signed_basis_range_ones_and_neg_ones hg).2]
  refine shear_compatible_box (sum_induction _ (fun β ↦ IsShearCompatible d g β (assembledFiltration W evenIndexEmbedding g β))
    (fun _ _ h h' ↦ by rw [signed_basis_filtration_add]; exact shear_compatible_box h h') ?_ fun l hl ↦ ?_) (shear_compatible_nnreal_smul (shear_compatible_of_even_support (by
    simpa [IsFinitelySupportedSubspace, replicatedSupport, negateInput] using
        (finitely_supported_top (W := W) (replicatedSupport (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))).2) fun σ hσ ↦ ?_) _)
  · simpa [signed_basis_filtration_zero] using shear_compatible_zero_of_off_residue ⟨∅, fun σ _ _ _ ↦ digit_smul_zero σ, by simp⟩
  · rw [signed_basis_single_nonnegative]
    simpa using shear_compatible_nnreal_smul (shear_compatible_single_coordinate hg (mem_range.1 hl) (x := kernelPartitionFiltration W)
      partitionFiltration_equivariant (ϱ := 1) (by simpa using partitionFiltration_le_self (W := W))) (β l + c).toNNReal
  · rw [(signed_basis_range_ones_and_neg_ones hg).2, ← complement_union_eq_box_of_disjoint (even_odd_coordinate_ranges_disjoint d d)]
    exact (rename_preserves_coordinate_opposites hσ.1).2

end Shukta.DigitFiltrations.CoordinateShears
end
end
end
end

section
@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space CoordinateShears

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

theorem even_basis_family_uniform (g : PrimePowerFinitaryAut p j) {σ} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    IsLocallyUniform fun ω α ↦ evalEvenResidueVector (basisImage g (i α)) ω :=
  transformed_basis_family_uniform evenIndexEmbedding g i

theorem even_basis_block_is_coordinate (g : PrimePowerFinitaryAut p j) l : (transformedCoordinateBlock evenIndexEmbedding g l).Is (evalEvenResidueVector (basisImage g l)) :=
  transformed_block_is_coordinate evenIndexEmbedding g l

theorem eval_even_vector_uniform_of_reduction_ne {a : PrimePowerCoordinateModule p j} (h : reduceFinsuppModPrime a ≠ 0) : IsLocallyUniform (evalEvenResidueVector a) := by
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame (m := 1) (fun _ ↦ a) (linearIndependent_unique_iff.2 h)
    ⟨fun _ ↦ 0, fun x y _ ↦ Subsingleton.elim x y⟩
  rw [← (hg 0 : basisImage g 0 = a)]
  exact transformed_basis_coordinate_uniform evenIndexEmbedding g 0

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)

include h hG

private theorem base_pairing_signed_model {g : PrimePowerFinitaryAut p j} {d : ℕ} {β : ℕ →₀ ℝ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ Finset.range d) :
    conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) = (β.sum fun _ b ↦ b) * (j * windowLogWidth η) := by
  have hN := up_filtration_has_constant_mass h hG
  show conePairing (V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (Finset.range d)) _ = _
  rw [basis_sum_eq_identity_of_supported_aut hN hg]
  exact basis_sum_pairing_signed_model hN hβ



theorem lifted_basis_sum_eq_of_span_eq g g' (s s' : Finset ℕ)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (basisImage g' '' s')) :
    basisFiltrationSum G g s = basisFiltrationSum G g' s' :=
  basis_filtration_sum_eq_of_span_eq (ι := evenIndexEmbedding) (up_filtration_has_constant_mass h hG) e

open Finset in
/-- A given basis change eventually fixes the base filtration, which then equals the sum formed from the transformed basis. -/
theorem eventually_base_fixed_and_eq_basis_sum g : ∀ᶠ d in atTop, (evenBasisAction W j).actOnFiltration2 g (baseFiltrationAtDepth G d) = baseFiltrationAtDepth G d ∧ baseFiltrationAtDepth G d = basisFiltrationSum G g (range d) := by
  have hN := up_filtration_has_constant_mass h hG
  filter_upwards [finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g] with d hd
  have hr := basis_sum_eq_identity_of_supported_aut (ι := evenIndexEmbedding) hN hd
  refine ⟨?_, hr⟩
  rw [even_basis_action_apply]
  show asymptoticSlope _ evenIndexEmbedding g • V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (range d) = V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (range d)
  rw [smul_basis_filtration_sum hN.is_equivariant_replication_family.eqv, mul_one, hr]

theorem eventually_base_pairing_signed_model (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) = (β.sum fun _ b ↦ b) * (j * windowLogWidth η) := by
  filter_upwards [eventually_aut_and_coeffs_supported g β] with d hd
  exact base_pairing_signed_model h hG hd.1 hd.2

theorem base_pairing_le_signed_model {d : ℕ} {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ Finset.range d) {u}
    (hu : IsShearCompatible d g β u) : conePairing (baseFiltrationAtDepth G d) u ≤ conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) := by
  rw [base_pairing_signed_model h hG hg hβ]
  exact shear_pairing_le_coefficient_mass (up_filtration_has_constant_mass h hG) hg hβ hu

open Finset in
theorem shear_compatible_box {d : ℕ} {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {β β' : ℕ →₀ ℝ} (hβ : β.support ⊆ range d)
    (hβ' : β'.support ⊆ range d) {u u'} (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u')
    (e : conePairing (baseFiltrationAtDepth G d) u = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β)) (e' : conePairing (baseFiltrationAtDepth G d) u' = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β')) :
    IsShearCompatible d g (β + β') (u ⊞₂ u') ∧ conePairing (baseFiltrationAtDepth G d) (u ⊞₂ u') = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g (β + β')) ∧
      conePairing (baseFiltrationAtDepth G d) (u ⊞₂ u') = conePairing (baseFiltrationAtDepth G d) u + conePairing (baseFiltrationAtDepth G d) u' := by
  have hs := Finsupp.support_add.trans (union_subset hβ hβ')
  have P := CoordinateShears.shear_compatible_box hu hu'
  have up := base_pairing_le_signed_model h hG hg hs P
  have low := pairing_sum_le_pairing_box (baseFiltrationAtDepth G d) u u'
  rw [base_pairing_signed_model h hG hg hβ] at e
  rw [base_pairing_signed_model h hG hg hβ'] at e'
  rw [(base_pairing_signed_model h hG hg hs), Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at up ⊢
  grind

theorem signed_model_eventually_shear_matched g β : IsEventuallyShearMatched G g β (assembledFiltration W evenIndexEmbedding g β) :=
  (eventually_aut_and_coeffs_supported g β).mono fun _ hd ↦ ⟨signed_basis_model_shear_compatible hd.1 hd.2, rfl⟩

theorem eventually_shear_matched_off_residue g {y} (hy : HasSupportOffResidueCoordinates p j y) : IsEventuallyShearMatched G g 0 y := by
  have hN := up_filtration_has_constant_mass h hG
  obtain ⟨I, hI, hO⟩ := hy
  filter_upwards [finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g] with d hd
  refine ⟨shear_compatible_zero_of_off_residue ⟨I, hI, hO⟩, ?_⟩
  rw [signed_basis_filtration_zero, cone_pairing_zero_right]
  show conePairing (V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (Finset.range d)) y = 0
  rw [basis_sum_eq_identity_of_supported_aut hN hd]
  exact pairing_eq_zero_of_disjoint_support (initial_coordinate_supports_disjoint (fun l ↦ hO _) d).symm (basis_filtration_sum_nonnegative hN.is_equivariant_replication_family) (basis_range_filtration_sum_supported hN.is_equivariant_replication_family.eqv hd) hI

open Finset Finsupp in
/-- A bounded equivariant filtration with the prescribed pairing is eventually shear matched with a single coordinate coefficient. -/
theorem eventually_matched_single_of_pairing g i {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0} (hle : Le x fun E ↦ ϱ • kernelPartitionFiltration W E)
    (hip : ∀ L, IsLocallyUniform L → conePairing (x L) (G.up (j + 1) L) = ϱ * (j * windowLogWidth η)) :
    IsEventuallyShearMatched G g (single i ϱ) (x (evalEvenResidueVector (basisImage g i))) := by
  have hN := up_filtration_has_constant_mass h hG
  filter_upwards [(finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and (eventually_gt_atTop i)] with d ⟨hd, hi⟩
  refine ⟨shear_compatible_single_coordinate hd hi hx hle, ?_⟩
  have hEvenBasisCoordinateUniform := transformed_basis_coordinate_uniform evenIndexEmbedding g i
  rw [base_pairing_signed_model h hG hd (support_single_subset.trans (singleton_subset_iff.2 (mem_range.2 hi))), sum_single_index rfl, ← hip _ hEvenBasisCoordinateUniform, cone_pairing_comm (x (transformedBasisCoordinate evenIndexEmbedding g i))]
  show conePairing (V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (range d)) _ = _
  rw [basis_sum_eq_identity_of_supported_aut hN hd]
  exact basis_sum_pairing_at_mem hN.is_equivariant_replication_family (mem_range.2 hi) fun σ hσ ↦ by rw [hx σ _ hEvenBasisCoordinateUniform, hσ]

theorem IsEventuallyShearMatched.box {g : PrimePowerFinitaryAut p j} {β β'} {u u'} (hu : IsEventuallyShearMatched G g β u) (hu' : IsEventuallyShearMatched G g β' u') :
    IsEventuallyShearMatched G g (β + β') (u ⊞₂ u') := by
  filter_upwards [hu, hu', eventually_aut_and_coeffs_supported g β, eventually_aut_and_coeffs_supported g β'] with d ⟨p₁, e₁⟩ ⟨p₂, e₂⟩ ⟨hd, hβ⟩ ⟨_, hβ'⟩
  exact (shear_compatible_box h hG hd hβ hβ' p₁ p₂ e₁ e₂).imp_right And.left

theorem IsEventuallyShearMatched.smul {g : PrimePowerFinitaryAut p j} {β} {u} (hu : IsEventuallyShearMatched G g β u) (c : ℝ≥0) : IsEventuallyShearMatched G g ((c : ℝ) • β) (c • u) := by
  filter_upwards [hu] with d ⟨hp, e⟩
  exact ⟨shear_compatible_nnreal_smul hp c, by rw [signed_basis_filtration_smul, cone_pairing_smul_right, cone_pairing_smul_right, e]⟩

open Finset in
theorem IsEventuallyShearMatched.local_subspace_mem_closed {g : PrimePowerFinitaryAut p j} {β} {u : ℕ → W.M.F} (hu : ∀ i, IsEventuallyShearMatched G g β (u i)) N : IsEventuallyShearMatched G g β (localSubspaceOrderHom u N) := by
  have ev : ∀ᶠ d in atTop, ∀ i ∈ range (N + 1), IsShearCompatible d g β (u i) ∧ conePairing (baseFiltrationAtDepth G d) (u i) = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) :=
    (eventually_all_finset _).2 fun i _ ↦ hu i
  filter_upwards [ev, eventually_aut_and_coeffs_supported g β] with d hd ⟨hg, hβ⟩
  have P := shear_compatible_finite_average (fun i ↦ (hu i).exists.choose_spec.1.1) fun i hi ↦ (hd i (mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (base_pairing_le_signed_model h hG hg hβ P) ?_⟩
  have low := (uniform_barycenter_properties u N).1 (baseFiltrationAtDepth G d)
  rw [sum_congr rfl fun i hi ↦ by rw [cone_pairing_comm, (hd i hi).2], sum_const, card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [cone_pairing_comm (localSubspaceOrderHom u N) (baseFiltrationAtDepth G d)]

theorem IsEventuallyShearMatched.evaluationFiber {g : PrimePowerFinitaryAut p j} C {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, IsEventuallyShearMatched G g (β v) (z v)) (s) :
    IsEventuallyShearMatched G g (∑ v ∈ C, β v) (realPlaceFourierKernel p C z s) := by
  filter_upwards [((eventually_aut_and_coeffs_supported g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v statusFlagWeight ↦
    (hz v statusFlagWeight).and (eventually_aut_and_coeffs_supported g (β v))))] with d ⟨⟨hd, hs⟩, statusFlagWeight⟩
  have P := shear_compatible_plane_convolution (fun v hv' ↦ (statusFlagWeight v hv').1.1) s
  refine ⟨P, le_antisymm (base_pairing_le_signed_model h hG hd hs P) ?_⟩
  rw [base_pairing_signed_model h hG hd hs, ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finset.sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun v hv' ↦ ?_) (sum_pairings_le_plane_pairing _)
  rw [(statusFlagWeight v hv').1.2, base_pairing_signed_model h hG hd (statusFlagWeight v hv').2.2]

theorem IsEventuallyShearMatched.move {g : PrimePowerFinitaryAut p j} {β} {u} (hu : IsEventuallyShearMatched G g β u) g' :
    IsEventuallyShearMatched G (g' * g) β (asymptoticSlope _ evenIndexEmbedding g' • u) := by
  have hN := up_filtration_has_constant_mass h hG
  filter_upwards [hu, eventually_aut_and_coeffs_supported g β, finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g', finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (g' * g)] with d ⟨hp, e⟩ ⟨hd, hβ⟩ hd' hCompositeAutSupported
  refine ⟨shear_compatible_smul_basis_change hd hβ hd' hp, ?_⟩
  have fix : asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g' • baseFiltrationAtDepth G d = baseFiltrationAtDepth G d := by
    show asymptoticSlope _ evenIndexEmbedding g' • V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (Finset.range d) = V evenIndexEmbedding (PrimePowerFiltration.up (j + 1) G) 1 (Finset.range d)
    rw [smul_basis_filtration_sum hN.is_equivariant_replication_family.eqv, mul_one, ← basis_sum_eq_identity_of_supported_aut hN hd']
  rw [base_pairing_signed_model h hG hCompositeAutSupported hβ, ← base_pairing_signed_model h hG hd hβ, ← e, ← pairing_smul_eq (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g') (baseFiltrationAtDepth G d) u, fix]

theorem IsEventuallyShearMatched.congr {g g' : PrimePowerFinitaryAut p j} {β β'} {u} (hu : IsEventuallyShearMatched G g β u) (e : assembledFiltration W evenIndexEmbedding g β = assembledFiltration W evenIndexEmbedding g' β') :
    IsEventuallyShearMatched G g' β' u := by
  filter_upwards [hu, eventually_aut_and_coeffs_supported g β, eventually_aut_and_coeffs_supported g' β'] with d hd ⟨hg, hβ⟩ ⟨hg', hβ'⟩
  obtain ⟨τ, hτ⟩ := exists_mirror_signed_filtration W j d
  have hO : assembledFiltration W oddIndexEmbedding g β = assembledFiltration W oddIndexEmbedding g' β' := by grind
  obtain ⟨⟨hoff, hAllSublatticeElementsSplit, hshift⟩, hip⟩ := hd
  exact ⟨⟨hoff, hAllSublatticeElementsSplit, fun σ hσ ↦ hO ▸ hshift σ hσ⟩, e ▸ hip⟩

open Submodule in
/-- Signed models with a common constant coefficient on the selected basis vectors coincide when the selected vectors span the same submodule. -/
theorem constant_weight_models_eq_of_span_eq (g g' : PrimePowerFinitaryAut p j) (s s' : Finset ℕ)
    (e : span (ZMod (p ^ (j + 1))) (basisImage g '' s) = span (ZMod (p ^ (j + 1))) (basisImage g' '' s'))
    (ϱ : ℝ≥0) (β β' : ℕ →₀ ℝ) (hβ : ∀ i, β i = if i ∈ s then (ϱ : ℝ) else 0)
    (hβ' : ∀ i, β' i = if i ∈ s' then (ϱ : ℝ) else 0) : assembledFiltration W evenIndexEmbedding g β = assembledFiltration W evenIndexEmbedding g' β' := by
  have hind : ∀ (t : Finset ℕ) (γ : ℕ →₀ ℝ), (∀ i, γ i = if i ∈ t then (ϱ : ℝ) else 0) →
      γ = (ϱ : ℝ) • ∑ l ∈ t, Finsupp.single l 1 := by
    intro t γ hγ
    ext i
    rw [hγ, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  have restricted_triple_conv_estimate : ∀ {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ}, span (ZMod (p ^ (j + 1))) (basisImage g '' s) =
      span (ZMod (p ^ (j + 1))) (basisImage g' '' s') → IsDeterminedBy (fun ω (l : s) ↦ transformedBasisCoordinate evenIndexEmbedding g l ω) fun ω (l : s') ↦ transformedBasisCoordinate evenIndexEmbedding g' l ω :=
    fun e ω ω' hz ↦ funext fun l ↦ eval_vector_determined_by_basis_span (by rw [← e]
                                                                            exact subset_span ⟨l, l.2, rfl⟩) ω ω' hz
  rw [hind s β hβ, hind s' β' hβ', signed_basis_filtration_smul, signed_basis_filtration_smul, signed_basis_sum_ones_eq_joint_full, signed_basis_sum_ones_eq_joint_full, partitionFiltration_eq_of_mutual_factor (restricted_triple_conv_estimate e) (restricted_triple_conv_estimate e.symm)]

theorem shear_matched_closure_is_closed_cone g : IsBoxCone (shearMatchedClosure G g) ∧ IsClosed (shearMatchedClosure G g) := by
  refine ⟨IsBoxCone.closure_preserves_convexity ⟨⟨0, ?_⟩, fun c u ⟨β, hu⟩ ↦ ⟨_, IsEventuallyShearMatched.smul h hG hu c⟩,
    fun u ⟨β, hu⟩ u' ⟨β', hu'⟩ ↦ ⟨_, IsEventuallyShearMatched.box h hG hu hu'⟩⟩, isClosed_closure⟩
  simpa [signed_basis_filtration_zero] using signed_model_eventually_shear_matched h hG g 0

private theorem eventually_matched_base_pairing {g : PrimePowerFinitaryAut p j} {β : ℕ →₀ ℝ} {u} (hu : IsEventuallyShearMatched G g β u) :
    ∀ᶠ d in atTop, conePairing (baseFiltrationAtDepth G d) u = (β.sum fun _ b ↦ b) * (j * windowLogWidth η) :=
  (hu.and (eventually_base_pairing_signed_model h hG g β)).mono fun _ hd ↦ hd.1.2.trans hd.2

variable (T : EquivariantRelativeUltralimit (evenBasisAction W j) (baseFiltrationAtDepth G))

/-- The relative embedding preserves distance, convolution, and pairing on the shear matched closure. -/
theorem embedding_preserves_matched_geometry {g : PrimePowerFinitaryAut p j} {u u'} (hu : u ∈ shearMatchedClosure G g) (hu' : u' ∈ shearMatchedClosure G g) :
    dist (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = dist u u' ∧ T.gradedTarget.actOnFiltration2 (u ⊞₂ u') = T.gradedTarget.actOnFiltration2 u ⊞₂ T.gradedTarget.actOnFiltration2 u' ∧
      conePairing (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = conePairing u u' := by
  set S : Set W.M.F := {u | ∃ β, IsEventuallyShearMatched G g β u}
  have hS : ∀ x ∈ S ×ˢ S, dist (T.gradedTarget.actOnFiltration2 x.1) (T.gradedTarget.actOnFiltration2 x.2) = dist x.1 x.2 := by
    rintro ⟨x, y⟩ ⟨⟨β, hx⟩, ⟨β', hy⟩⟩
    refine (EquivariantRelativeUltralimit.embedding_isometric_and_box_of_add T ?_).1
    filter_upwards [eventually_matched_base_pairing h hG hx, eventually_matched_base_pairing h hG hy, eventually_matched_base_pairing h hG (IsEventuallyShearMatched.box h hG hx hy)] with d e e' e''
    rw [e, e', e'', Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl, add_mul]
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]
                                               aesop
  have hdist : dist (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F ↦ dist (T.gradedTarget.actOnFiltration2 x.1) (T.gradedTarget.actOnFiltration2 x.2)) (g := fun x ↦ dist x.1 x.2) hS
      (by have := T.gradedTarget.lipschitz_filtration_morphism.continuous
          fun_prop) continuous_dist hmem
  have hip : conePairing (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = conePairing u u' := by
    have e := dist_sq_eq_norm_sq_sub_pairing (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u')
    have e' := dist_sq_eq_norm_sq_sub_pairing u u'
    rw [hdist, T.gradedTarget.morphism_filtration_norm, T.gradedTarget.morphism_filtration_norm] at e
    linarith
  exact ⟨hdist, T.gradedTarget.filtration_action_convolution hip, hip⟩

theorem embedding_preserves_matched_averages {g : PrimePowerFinitaryAut p j} {u : ℕ → W.M.F} (hu : ∀ i, u i ∈ shearMatchedClosure G g) N :
    T.gradedTarget.actOnFiltration2 (localSubspaceOrderHom u N) = localSubspaceOrderHom (fun i ↦ T.gradedTarget.actOnFiltration2 (u i)) N :=
  map_uniform_barycenter_of_isometry ((shear_matched_closure_is_closed_cone h hG g).1.is_nonempty_closed_geodesic_convex isClosed_closure) (fun _ hx _ hy ↦ (embedding_preserves_matched_geometry h hG T hx hy).1) hu N

/-- The relative embedding preserves projective convolution on matched families, yielding the corresponding weighted decomposition for lifts. -/
theorem embedding_preserves_plane_convolution {g : PrimePowerFinitaryAut p j} C {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, IsEventuallyShearMatched G g (β v) (z v)) (s) :
    T.gradedTarget.actOnFiltration2 (realPlaceFourierKernel p C z s) = realPlaceFourierKernel p C (fun v ↦ T.gradedTarget.actOnFiltration2 (z v)) s := by
  refine T.bot C z s ?_
  filter_upwards [((eventually_all_finset C).2 fun v statusFlagWeight ↦ eventually_matched_base_pairing h hG (hz v statusFlagWeight)), eventually_matched_base_pairing h hG (IsEventuallyShearMatched.evaluationFiber h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl]

end Shukta.DigitFiltrations
end
end
end

section
section
@[expose] public section
open Finset Finsupp

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

/-- Convolves successor filtrations on selected basis coordinates and ordinary lifts on the remaining coordinates below the cutoff. -/
def selectedSuccessorBasisSum (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (d : ℕ) : W.M.F :=
  finsetBoxFold (Finset.range d) fun l ↦ if l ∈ s then prependDigitFiltration G (evalEvenResidueVector (basisImage g l)) else G.up (j + 1) (evalEvenResidueVector (basisImage g l))

/-- An adapted basis is supported below the cutoff and spans the specified residue submodule through the reductions of its selected basis vectors. -/
def IsAdaptedResidueBasis (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (d : ℕ) (IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)) : Prop :=
  finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧ s ⊆ Finset.range d ∧ IndicatorTermIndex = Submodule.span (ZMod p) ((fun l ↦ reduceFinsuppModPrime (basisImage g l)) '' s)

open Classical in
/-- Uses an adapted basis to lift a residue submodule to a filtration, with zero as the default when no adapted basis exists. -/
def submoduleFiltrationLift (G : PrimePowerFiltration W j) (IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)) (d : ℕ) : W.M.F :=
  if h : ∃ constantSetExponent : PrimePowerFinitaryAut p j × Finset ℕ, IsAdaptedResidueBasis constantSetExponent.1 constantSetExponent.2 d IndicatorTermIndex then selectedSuccessorBasisSum G h.choose.1 h.choose.2 d else 0

/-- The submodule of residue vectors supported on indices below the specified cutoff. -/
def residueCoordinateRange (p d : ℕ) [Fact p.Prime] : Submodule (ZMod p) (DigitVector p) :=
  Finsupp.supported _ _ (Finset.range d : Set ℕ)

/-- The filtration lift of the full residue coordinate range. -/
def fullRangeFiltrationLift (G : PrimePowerFiltration W j) (d : ℕ) : W.M.F := submoduleFiltrationLift G (residueCoordinateRange p d) d

/-- Convolves the tail complements of the selected basis coordinates with the complement of the full even coordinate block. -/
def fullExtensionOpposite (D : SingleDigitFiltrationSystem W) (η l : ℝ) (g : PrimePowerFinitaryAut p j) (d : ℕ) : W.M.F :=
  finsetBoxFold (Finset.range d) (fun i ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) ⊞₂ digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)

/-- Convolves the lift of a functional kernel restricted to the coordinate range with the full extension opposite. -/
def truncatedDualKernelFiltration (D : SingleDigitFiltrationSystem W) (η l : ℝ) (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (φ : DigitCovector p) (d : ℕ) : W.M.F :=
  submoduleFiltrationLift G (LinearMap.ker φ ⊓ residueCoordinateRange p d) d ⊞₂ fullExtensionOpposite D η l g d

open Classical in
/-- Constructs the kernel filtration at a cutoff containing the functional support, with zero as the default when no cutoff exists. -/
def dualKernelFiltration (D : SingleDigitFiltrationSystem W) (η l : ℝ) (G : PrimePowerFiltration W j) (φ : DigitCovector p) : W.M.F :=
  if h : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 then truncatedDualKernelFiltration D η l G 1 φ h.choose else 0

end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section
open Finset Finsupp

noncomputable section

namespace Shukta.DigitFiltrations

variable {p : ℕ} [Fact p.Prime] {j d : ℕ} {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ}
  {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)}

namespace DigitFrameOperations

theorem two_le_residue_prime (p j : ℕ) [hp : Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  hp.out.two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

def inducedValuation : PrimePowerFinitaryAut p j →* finitaryLinearAutomorphismGroup (ZMod p) := (exists_surjective_finitary_mod_prime (p := p) (n := j)).choose

theorem reduce_aut_apply_vector (g : PrimePowerFinitaryAut p j) (a : PrimePowerCoordinateModule p j) : (inducedValuation g).1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a) :=
  (exists_surjective_finitary_mod_prime (p := p) (n := j)).choose_spec.2.1 g a

theorem base_digit_nat_cast (n : ℕ) : zmodBaseDigit p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [zmodBaseDigit, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p j.succ_ne_zero)]

theorem zero_digit_nat_lift_eq (x : ZMod p) : zmodBaseDigit p 0 (x.val : ZMod (p ^ (j + 1))) = x := by
  rw [base_digit_nat_cast, ZMod.natCast_zmod_val]

theorem reduce_residue_vector_apply (a : PrimePowerCoordinateModule p j) (l : ℕ) : reduceFinsuppModPrime a l = zmodBaseDigit p 0 (a l) := rfl

theorem reduce_residue_basis_vector (l : ℕ) : reduceFinsuppModPrime (residueBasisVector l : PrimePowerCoordinateModule p j) = Finsupp.single l 1 := by
  simpa [reduceFinsuppModPrime, residueBasisVector] using congrArg (single l) (base_digit_nat_cast (p := p) (j := j) 1)

theorem reduce_residue_vector_add (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a + b) = reduceFinsuppModPrime a + reduceFinsuppModPrime b := by
  ext l; simp only [reduce_residue_vector_apply, Finsupp.add_apply, lowest_digit_add]

theorem reduce_residue_vector_smul (c : ZMod (p ^ (j + 1))) (a : PrimePowerCoordinateModule p j) :
    reduceFinsuppModPrime (c • a) = zmodBaseDigit p 0 c • reduceFinsuppModPrime a := by
  ext l; simp only [reduce_residue_vector_apply, Finsupp.smul_apply, smul_eq_mul, lowest_digit_mul]

private theorem reduce_residue_vector_sub (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a - b) = reduceFinsuppModPrime a - reduceFinsuppModPrime b :=
  eq_sub_of_add_eq (by rw [← reduce_residue_vector_add, sub_add_cancel])

theorem reduce_residue_vector_surjective : Function.Surjective (reduceFinsuppModPrime : PrimePowerCoordinateModule p j → DigitVector p) := fun x ↦
  ⟨x.mapRange (fun c ↦ (c.val : ZMod (p ^ (j + 1)))) (by simp), by
    ext l; rw [reduce_residue_vector_apply, mapRange_apply, zero_digit_nat_lift_eq]⟩

theorem reduction_mem_coordinate_submodule {a : PrimePowerCoordinateModule p j} (h : a.support ⊆ s) : reduceFinsuppModPrime a ∈ finiteCoordinateSubmodule (ZMod p) s :=
  mem_coordinate_submodule_iff_support.2 (support_mapRange.trans h)

theorem reduced_aut_apply_single (g : PrimePowerFinitaryAut p j) (l : ℕ) :
    (inducedValuation g).1 (single l 1) = reduceFinsuppModPrime (basisImage g l) := by
  rw [← reduce_residue_basis_vector, reduce_aut_apply_vector]

theorem reduced_basis_image_ne_zero (g : PrimePowerFinitaryAut p j) (l : ℕ) : reduceFinsuppModPrime (basisImage g l) ≠ 0 := by
  rw [← reduced_aut_apply_single, LinearEquiv.map_ne_zero_iff]
  exact single_ne_zero.2 one_ne_zero

theorem residue_coordinate_range_mono {d d' : ℕ} (h : d ≤ d') : residueCoordinateRange p d ≤ residueCoordinateRange p d' :=
  supported_mono (coe_subset.2 (range_mono h))

private theorem span_projective_frame_eq_basis_span (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) :
    Submodule.span (ZMod p) ((fun l => reduceFinsuppModPrime (basisImage g l)) '' s) =
      (finiteCoordinateSubmodule (ZMod p) s).map (inducedValuation g).1.toLinearMap := by
  rw [coordinate_submodule_eq_span_single, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ ↦ (reduced_aut_apply_single g l).symm)

theorem adapted_basis_iff_mapped_coordinate_span : IsAdaptedResidueBasis g s d IndicatorTermIndex ↔
    finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧ s ⊆ range d ∧ IndicatorTermIndex = (finiteCoordinateSubmodule (ZMod p) s).map (inducedValuation g).1.toLinearMap := by
  rw [IsAdaptedResidueBasis, span_projective_frame_eq_basis_span]

theorem range_adapted_basis_for_full (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : IsAdaptedResidueBasis g (range d) d (residueCoordinateRange p d) :=
  adapted_basis_iff_mapped_coordinate_span.2 ⟨hg, subset_rfl, (supported_aut_maps_range_onto_range (g := inducedValuation g) ⟨fun l hl ↦ by rw [reduced_aut_apply_single, basisImage, hg.1 l hl, ← residueBasisVector, reduce_residue_basis_vector], fun l hl ↦ by rw [reduced_aut_apply_single]; exact support_mapRange.trans (hg.2 l hl)⟩).symm⟩

theorem empty_adapted_basis_for_bot (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : IsAdaptedResidueBasis g ∅ d ⊥ :=
  ⟨hg, by simp, by simp⟩


end DigitFrameOperations

open DigitFrameOperations

namespace IsAdaptedResidueBasis

theorem finrank_eq_adapted_index_card (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) : Module.finrank (ZMod p) IndicatorTermIndex = s.card := by
  obtain ⟨-, -, rfl⟩ := adapted_basis_iff_mapped_coordinate_span.1 h
  rw [LinearEquiv.finrank_map_eq, finrank_finite_coordinate_submodule]

theorem mono (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) {d' : ℕ} (hd : d ≤ d') : IsAdaptedResidueBasis g s d' IndicatorTermIndex :=
  ⟨aut_supported_in_larger_range h.1 hd, h.2.1.trans (range_mono hd), h.2.2⟩

theorem join_closed (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) (h' : IsAdaptedResidueBasis g s' d otherResidueSubmodule) :
    IsAdaptedResidueBasis g (s ∪ s') d (IndicatorTermIndex ⊔ otherResidueSubmodule) :=
  ⟨h.1, union_subset h.2.1 h'.2.1, by
    rw [h.2.2, h'.2.2, coe_union, Set.image_union, Submodule.span_union]⟩

theorem meet_closed (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) (h' : IsAdaptedResidueBasis g s' d otherResidueSubmodule) :
    IsAdaptedResidueBasis g (s ∩ s') d (IndicatorTermIndex ⊓ otherResidueSubmodule) := by
  obtain ⟨hg, hs, rfl⟩ := adapted_basis_iff_mapped_coordinate_span.1 h
  obtain ⟨-, -, rfl⟩ := adapted_basis_iff_mapped_coordinate_span.1 h'
  refine adapted_basis_iff_mapped_coordinate_span.2 ⟨hg, inter_subset_left.trans hs, ?_⟩
  rw [← Submodule.map_inf _ (DigitFrameOperations.inducedValuation g).1.injective, finiteCoordinateSubmodule, finiteCoordinateSubmodule, finiteCoordinateSubmodule, coe_inter,
    supported_inter]

theorem move (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g' d)
    (e : ∀ a, reduceFinsuppModPrime a ∈ IndicatorTermIndex ↔ reduceFinsuppModPrime (g'.1 a) ∈ otherResidueSubmodule) : IsAdaptedResidueBasis (g' * g) s d otherResidueSubmodule := by
  refine ⟨mul_aut_supported_in_range hg h.1, h.2.1, ?_⟩
  have key : otherResidueSubmodule = IndicatorTermIndex.map (DigitFrameOperations.inducedValuation g').1.toLinearMap := by
    ext w
    obtain ⟨a, ha⟩ := reduce_residue_vector_surjective (j := j) ((DigitFrameOperations.inducedValuation g').1.symm w)
    rw [Submodule.mem_map_equiv, ← ha, e a, ← reduce_aut_apply_vector, ha, LinearEquiv.apply_symm_apply]
  rw [key, h.2.2, Submodule.map_span, Set.image_image]
  exact congrArg _ (Set.image_congr fun l _ ↦ reduce_aut_apply_vector g' (basisImage g l))

end IsAdaptedResidueBasis

/-- Two submodules of a residue coordinate range admit a common adapted basis that also represents their join by union and their meet by intersection. -/
theorem exists_common_adapted_residue_basis {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)} {d : ℕ} (h : IndicatorTermIndex ≤ residueCoordinateRange p d)
    (h' : otherResidueSubmodule ≤ residueCoordinateRange p d) :
    ∃ (g : PrimePowerFinitaryAut p j) (s s' : Finset ℕ), IsAdaptedResidueBasis g s d IndicatorTermIndex ∧ IsAdaptedResidueBasis g s' d otherResidueSubmodule ∧
      IsAdaptedResidueBasis g (s ∪ s') d (IndicatorTermIndex ⊔ otherResidueSubmodule) ∧ IsAdaptedResidueBasis g (s ∩ s') d (IndicatorTermIndex ⊓ otherResidueSubmodule) := by
  obtain ⟨k, s, s', hk, hs, hs', rfl, rfl⟩ := exists_common_coordinate_basis h h'
  obtain ⟨g, rfl, hg⟩ := (exists_surjective_finitary_mod_prime (p := p) (n := j)).choose_spec.2.2 _ d hk
  have hA := adapted_basis_iff_mapped_coordinate_span.2 ⟨hg, hs, rfl⟩; have hA' := adapted_basis_iff_mapped_coordinate_span.2 ⟨hg, hs', rfl⟩
  exact ⟨g, s, s', hA, hA', hA.join_closed hA', hA.meet_closed hA'⟩

/-- Every submodule of a finite residue coordinate range admits an adapted basis. -/
theorem exists_adapted_residue_basis {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)} {d : ℕ} (h : IndicatorTermIndex ≤ residueCoordinateRange p d) :
    ∃ (g : PrimePowerFinitaryAut p j) (s : Finset ℕ), IsAdaptedResidueBasis g s d IndicatorTermIndex :=
  let ⟨g, s, _, hA, _⟩ := exists_common_adapted_residue_basis (j := j) h h; ⟨g, s, hA⟩

namespace DigitFrameOperations

private theorem finite_dimensional_coordinate_submodule (s : Finset ℕ) : FiniteDimensional (ZMod p) (finiteCoordinateSubmodule (ZMod p) s) :=
  Module.Finite.equiv (supportedEquivFinsupp (M := ZMod p) (R := ZMod p) (s : Set ℕ)).symm

attribute [local instance] finite_dimensional_coordinate_submodule

/-- A vector supported in the range with nonzero reduction can be included in a basis adapted to a prescribed residue submodule. -/
theorem exists_adapted_basis_containing_vector (h : IndicatorTermIndex ≤ residueCoordinateRange p d) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0)
    (hVectorSupportBound : a.support ⊆ range d) :
    ∃ (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (i : ℕ), IsAdaptedResidueBasis g s d IndicatorTermIndex ∧ i < d ∧ basisImage g i = a := by
  obtain ⟨g₀, s, s', hA, hA', -, -⟩ :=
    exists_common_adapted_residue_basis (j := j) h ((Submodule.span_singleton_le_iff_mem _ _).2 (reduction_mem_coordinate_submodule hVectorSupportBound))
  obtain ⟨i, rfl⟩ := card_eq_one.1 (hA'.finrank_eq_adapted_index_card.symm.trans (finrank_span_singleton ha))
  have hi : i < d := mem_range.1 (hA'.2.1 (mem_singleton_self i))
  obtain ⟨c, hc⟩ : ∃ c : ZMod p, c • reduceFinsuppModPrime (basisImage g₀ i) = reduceFinsuppModPrime a := by
    have h2 := hA'.2.2; rw [coe_singleton, Set.image_singleton] at h2
    exact Submodule.mem_span_singleton.1 (h2 ▸ Submodule.mem_span_singleton_self _)
  set v := (g₀⁻¹).1 a with statusFlagWeight
  have hbv : reduceFinsuppModPrime v = c • single i 1 := by
    rw [statusFlagWeight, ← reduce_aut_apply_vector, ← hc, map_smul, reduce_aut_apply_vector, ← reduce_residue_basis_vector]
    congr 2
    exact g₀.1.symm_apply_apply _
  have hc0 : c ≠ 0 := fun h0 ↦ ha (by rw [← hc, h0, zero_smul])
  have hCoordinateReduction : zmodBaseDigit p 0 (v i) = c := by simpa [reduce_residue_vector_apply] using congrArg (· i) hbv
  set w := v - residueBasisVector i with hw
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (PrimePowerCoordinateModule p j) := lapply i
  have hunit : IsUnit (1 + ψ w) := (is_unit_iff_lowest_digit_ne_zero _).2 (by simp [ψ, w, hCoordinateReduction, hc0])
  have hFunctionalVanishesOffPivot : ∀ l, l ≠ i → ψ (single l 1) = 0 := fun l hl ↦
    single_eq_of_ne (Ne.symm hl)
  have hψ : ∀ᶠ n in Filter.atTop, ψ (single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨i + 1, fun n hn ↦ hFunctionalVanishesOffPivot n (by omega)⟩
  set m : PrimePowerFinitaryAut p j := finitaryDilatransvection ψ w hunit hψ
  have hLinearFormulaBound : ∀ x, m.1 x = x + ψ x • w := finitary_dilatransvection_apply hunit hψ
  have hbw : reduceFinsuppModPrime w = (c - 1) • single i 1 := by
    rw [hw, reduce_residue_vector_sub, hbv, reduce_residue_basis_vector, sub_smul, one_smul]
  have hReductionPreservesSelectedSpan : ∀ x ∈ finiteCoordinateSubmodule (ZMod p) s, (inducedValuation m).1 x ∈ finiteCoordinateSubmodule (ZMod p) s := by
    intro x hx
    obtain ⟨b, rfl⟩ := reduce_residue_vector_surjective (j := j) x
    rw [reduce_aut_apply_vector, hLinearFormulaBound, reduce_residue_vector_add, reduce_residue_vector_smul, hbw]
    refine Submodule.add_mem _ hx ?_
    by_cases his : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (single_mem_coordinate_submodule his))
    · have : reduceFinsuppModPrime b i = 0 := notMem_support_iff.1 fun h ↦ his (mem_coordinate_submodule_iff_support.1 hx h)
      rw [show zmodBaseDigit p 0 (ψ b) = 0 from this, zero_smul]; exact Submodule.zero_mem _
  have hCountablySpanningIci : (finiteCoordinateSubmodule (ZMod p) s).map (inducedValuation m).1.toLinearMap = finiteCoordinateSubmodule (ZMod p) s :=
    Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 hReductionPreservesSelectedSpan)
      (by rw [LinearEquiv.finrank_map_eq])
  refine ⟨g₀ * m, s, i, adapted_basis_iff_mapped_coordinate_span.2 ⟨mul_aut_supported_in_range hA.1 (dilatransvection_supported_in_range hunit hψ (fun l hl ↦ hFunctionalVanishesOffPivot l (by omega)) (Submodule.sub_mem _
    (supported_aut_maps_range_into_range (inv_aut_supported_in_range hA.1) (mem_coordinate_submodule_iff_support.2 hVectorSupportBound)) (single_mem_coordinate_submodule (mem_range.2 hi)))), hA.2.1, ?_⟩, hi, ?_⟩
  · rw [(adapted_basis_iff_mapped_coordinate_span.1 hA).2.2]
    conv_lhs => rw [← hCountablySpanningIci]
    rw [← Submodule.map_comp, map_mul]
    rfl
  · show g₀.1 (m.1 (residueBasisVector i)) = a
    rw [hLinearFormulaBound, show ψ (residueBasisVector i) = 1 from single_eq_same, one_smul, hw, add_sub_cancel]
    exact g₀.1.apply_symm_apply a

theorem exists_matrix_of_finitely_supported_rows (h : IsAdaptedResidueBasis g s d IndicatorTermIndex) (h' : IsAdaptedResidueBasis g' s' d IndicatorTermIndex) :
    ∃ (π : Equiv.Perm (Fin d)) (M : Matrix (Fin d) (Fin d) (ZMod (p ^ (j + 1)))), IsUnit M ∧
      (∀ α : Fin d, (π α : ℕ) ∈ s' ↔ (α : ℕ) ∈ s) ∧
      (∀ α β : Fin d, (α : ℕ) ∈ s → (β : ℕ) ∉ s → zmodBaseDigit p 0 (M α β) = 0) ∧
      ∀ α, basisImage g' (π α) = ∑ β, M α β • basisImage g β := by
  classical
  have H : ∀ t ⊆ range d, Fintype.card {α : Fin d // (α : ℕ) ∈ t} = t.card := fun t ht ↦
    (Fintype.card_congr ⟨fun α ↦ ⟨α, α.2⟩, fun x ↦ ⟨⟨x, mem_range.1 (ht x.2)⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_coe t)
  let e := Fintype.equivOfCardEq ((H s h.2.1).trans (h.finrank_eq_adapted_index_card.symm.trans (h'.finrank_eq_adapted_index_card.trans (H s' h'.2.1).symm)))
  set π := e.extendSubtype
  have hIn := mul_aut_supported_in_range (inv_aut_supported_in_range h.1) h'.1
  refine ⟨π, _, is_unit_supported_aut_matrix hIn π, fun α ↦ ⟨not_imp_not.1 (e.extendSubtype_not_mem α), e.extendSubtype_mem α⟩, fun α β hα hβ ↦ ?_, fun α ↦ ?_⟩
  · have hmem : reduceFinsuppModPrime (basisImage g' (π α)) ∈ IndicatorTermIndex :=
      h'.2.2 ▸ Submodule.subset_span ⟨_, mem_coe.2 (e.extendSubtype_mem α hα), rfl⟩
    obtain ⟨y, hy, hMappedVectorWitness⟩ := (adapted_basis_iff_mapped_coordinate_span.1 h).2.2 ▸ hmem
    have hReductionComparison : reduceFinsuppModPrime ((g⁻¹).1 (basisImage g' (π α))) = y := by
      rw [← reduce_aut_apply_vector, ← hMappedVectorWitness, LinearEquiv.coe_coe, map_inv]
      exact (inducedValuation g).1.symm_apply_apply y
    exact (congrArg (· β) hReductionComparison).trans (notMem_support_iff.1 fun hb ↦ hβ (mem_coordinate_submodule_iff_support.1 hy hb))
  · rw [show basisImage g' (π α) = g.1 ((g⁻¹ * g').1 (residueBasisVector (π α))) from (g.1.apply_symm_apply _).symm, eq_sum_single_of_supported_in_range
      (supported_aut_maps_range_into_range hIn (single_mem_coordinate_submodule (mem_range.2 (π α).2))), map_sum]
    exact sum_congr rfl fun β _ ↦ map_smul _ _ _

/-- A finitely supported nonzero functional admits a sparse basis change whose nonpivot columns span its kernel at any cutoff containing the support. -/
theorem exists_sparse_basis_for_dual_kernel {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) :
    ∃ (g : PrimePowerFinitaryAut p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ l, l ∈ t ↔ φ (single l 1) ≠ 0) ∧ (∀ l ∉ t, basisImage g l = residueBasisVector l) ∧ basisImage g i = residueBasisVector i ∧
    (∀ l, (basisImage g l).support ⊆ {l, i}) ∧
    ∀ d, t ⊆ range d →
      IsAdaptedResidueBasis g ((range d).erase i) d (LinearMap.ker φ ⊓ residueCoordinateRange p d) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
  set t := (range N).filter fun l ↦ φ (single l 1) ≠ 0
  have hmem : ∀ l, l ∈ t ↔ φ (single l 1) ≠ 0 := fun l ↦
    mem_filter.trans (and_iff_right_of_imp fun h ↦ mem_range.2 (not_le.1 fun hl ↦ h (hN l hl)))
  obtain ⟨i, hi⟩ : t.Nonempty := nonempty_iff_ne_empty.2 fun h0 ↦ hφ.1 (Finsupp.basisSingleOne.ext fun l ↦ by
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]; exact not_not.1 fun h ↦ by simpa [h0] using (hmem l).2 h)
  have h0 := (hmem i).1 hi
  set c : ℕ → ZMod (p ^ (j + 1)) := Function.update (fun l ↦
    ((-φ (single l 1) / φ (single i 1) : ZMod p).val : ZMod (p ^ (j + 1)))) i 0
  have hci : c i = 0 := Function.update_self ..
  have hExtensionProperty : ∀ l, l ≠ i →
      c l = ((-φ (single l 1) / φ (single i 1) : ZMod p).val : _) :=
    fun l hl ↦ Function.update_of_ne hl ..
  have hc0 : ∀ l, l ∉ t → c l = 0 := fun l hl ↦ by
    simp [hExtensionProperty l fun h ↦ hl (h ▸ hi), not_not.1 (mt (hmem l).2 hl)]
  set ψ : Module.Dual (ZMod (p ^ (j + 1))) (PrimePowerCoordinateModule p j) := linearCombination _ c
  have hψs : ∀ l, ψ (single l 1) = c l := fun l ↦ by simp [ψ]
  have hunit : IsUnit (1 + ψ (residueBasisVector i)) := by simp [residueBasisVector, hψs, hci]
  have hψ : ∀ᶠ n in Filter.atTop, ψ (single n 1) = 0 :=
    Filter.eventually_atTop.2 ⟨N, fun n hn ↦ by
      rw [hψs, hc0 n fun h ↦ (hmem n).1 h (hN n hn)]⟩
  set g : PrimePowerFinitaryAut p j := finitaryDilatransvection ψ (residueBasisVector i) hunit hψ
  have hfr : ∀ l, basisImage g l = residueBasisVector l + c l • residueBasisVector i := fun l ↦ by rw [basisImage, finitary_dilatransvection_apply, residueBasisVector, hψs]
  have hsupp : ∀ l, (basisImage g l).support ⊆ {l, i} := fun l ↦ by
    rw [hfr]
    exact support_add.trans (union_subset (support_single_subset.trans (by simp)) (support_smul.trans (support_single_subset.trans (by simp))))
  refine ⟨g, i, t, hi, hmem, fun l hl ↦ by rw [hfr, hc0 l hl, zero_smul, add_zero], by rw [hfr, hci, zero_smul, add_zero], hsupp, fun d htd ↦ ?_⟩
  refine ⟨dilatransvection_supported_in_range hunit hψ
    (fun l hl ↦ by rw [hψs, hc0 l fun h ↦ by have := mem_range.1 (htd h); omega])
    (single_mem_coordinate_submodule (htd hi)), erase_subset _ _, ?_⟩
  have : FiniteDimensional (ZMod p) (residueCoordinateRange p d) := finite_dimensional_coordinate_submodule _
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨l, hl, rfl⟩
    have hl' := mem_erase.1 (mem_coe.1 hl)
    refine ⟨?_, reduction_mem_coordinate_submodule ((hsupp l).trans ?_)⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only
      rw [hfr, reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector, residueBasisVector, reduce_residue_basis_vector, hExtensionProperty l hl'.1, zero_digit_nat_lift_eq, map_add,
        map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [insert_subset_iff, mem_range.1 hl'.2, mem_range.1 (htd hi)]
  · have hlt : LinearMap.ker φ ⊓ residueCoordinateRange p d < residueCoordinateRange p d := lt_of_le_of_ne inf_le_right fun h ↦
      h0 (show single i (1 : ZMod p) ∈ LinearMap.ker φ ⊓ residueCoordinateRange p d by
        rw [h]; exact single_mem_coordinate_submodule (htd hi)).1
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 : Module.finrank (ZMod p) (residueCoordinateRange p d) = d := (finrank_finite_coordinate_submodule (range d)).trans (card_range d)
    rw [span_projective_frame_eq_basis_span, LinearEquiv.finrank_map_eq, finrank_finite_coordinate_submodule,
      card_erase_of_mem (htd hi), card_range]
    omega

end DigitFrameOperations

end Shukta.DigitFiltrations
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

namespace DigitFrameOperations

def toRealCoordinates (G : PrimePowerFiltration W j) (c : Prop) [Decidable c] : PrimePowerFiltration W (j + 1) :=
  fun L ↦ if c then prependDigitFiltration G L else G.up (j + 1) L

theorem selected_successor_sum_eq_conditional (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (d : ℕ) :
    selectedSuccessorBasisSum G g s d = finsetBoxFold (range d) fun l => toRealCoordinates G (l ∈ s) (evalEvenResidueVector (basisImage g l)) := rfl

theorem conditional_successor_of_true (G : PrimePowerFiltration W j) {c : Prop} [Decidable c] (hc : c) : toRealCoordinates G c = prependDigitFiltration G :=
  funext fun _ ↦ by simp [toRealCoordinates, hc]

theorem conditional_successor_of_false (G : PrimePowerFiltration W j) {c : Prop} [Decidable c] (hc : ¬c) : toRealCoordinates G c = G.up (j + 1) :=
  funext fun _ ↦ by simp [toRealCoordinates, hc]

theorem eval_even_basis_uniform (g : PrimePowerFinitaryAut p j) (l : ℕ) : IsLocallyUniform (evalEvenResidueVector (basisImage g l)) := eval_even_vector_uniform_of_reduction_ne (reduced_basis_image_ne_zero g l)

theorem basis_coordinates_independent (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) : IsIndependentDigitFamily fun i : s => evalEvenResidueVector (basisImage g i) :=
  (locally_uniform_pi_iff.1 (even_basis_family_uniform g (Function.Embedding.subtype (· ∈ s)))).2

theorem uniform_pair_of_uniform_frame {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → DigitSampleSpace → Γ} (hE : IsLocallyUniform fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    IsLocallyUniform (commonRefinement (E a) (E b)) :=
  hE.comp (equal_fiber_sizes_of_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ ↦ Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ ↦ ⟨Function.update (fun _ ↦ v) a u, by simp [Function.update_of_ne hab.symm]⟩)

private theorem box_add_nat_smul_of_le {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (DigitSampleSpace → Γ) → W.M.F} (hxy : Le x y)
    {L L' : DigitSampleSpace → Γ} (hL : IsLocallyUniform (commonRefinement L L')) (k : ℕ) :
    MetricCone.box (x fun ω => L ω + k * L' ω) (y L') = MetricCone.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : IsLocallyUniform (commonRefinement (fun ω ↦ L ω + k * L' ω) L') := hL.comp (equal_fiber_sizes_of_equiv
      (⟨fun v : Γ × Γ ↦ (v.1 + k * v.2, v.2), fun v : Γ × Γ ↦ (v.1 - k * v.2, v.2),
        fun v ↦ by simp, fun v ↦ by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem hom_eval_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    constraintProjection q ι (∑ β, c β • a β) = windowLogLinearForm c fun β => constraintProjection q ι (a β) := funext fun ω ↦ by
  show LinearDigitRenamings.ev q ι ω (∑ β, c β • a β) = ∑ β, c β * LinearDigitRenamings.ev q ι ω (a β)
  simp


variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : DigitSampleSpace → ZMod (p ^ (j + 1))}

include h hG

theorem conditional_successor_regular : IsEquivariantReplicationFamily (toRealCoordinates G c) :=
  if hc : c then conditional_successor_of_true G hc ▸ hG.successor_filtration_regular h else conditional_successor_of_false G hc ▸ (hG.up_filtration_properties h j.le_succ).1

theorem conditional_successor_unit_invariant (β : (ZMod (p ^ (j + 1)))ˣ) (hL : IsLocallyUniform L) :
    toRealCoordinates G c (fun ω => β * L ω) = toRealCoordinates G c L :=
  if hc : c then conditional_successor_of_true G hc ▸ hG.prepend_digit_unit_invariant h β hL
  else conditional_successor_of_false G hc ▸ (hG.up_filtration_properties h j.le_succ).2.2.2.1 β L hL

theorem conditional_successor_mono (hc : c → c') : Le (toRealCoordinates G c) (toRealCoordinates G c') := by
  unfold toRealCoordinates; by_cases h1 : c <;> by_cases h2 : c' <;> simp only [h1, h2, ↓reduceIte]
  exacts [hG.prepend_digit_flat h, absurd (hc h1) h2, hG.up_le_prepend_digit, (hG.up_filtration_properties h j.le_succ).2.1]

theorem conditional_successor_le_full : Le (toRealCoordinates G c) (kernelPartitionFiltration W) :=
  if hc : c then conditional_successor_of_true G hc ▸ hG.prepend_digit_le_full h else conditional_successor_of_false G hc ▸ (hG.up_filtration_properties h j.le_succ).2.2.1

theorem conditional_successor_prime_shear (hL : IsLocallyUniform (commonRefinement L L')) :
    toRealCoordinates G c (fun ω => L ω + p * L' ω) ⊞₂ toRealCoordinates G c' L' = toRealCoordinates G c L ⊞₂ toRealCoordinates G c' L' := by
  by_cases hc : c → c'
  · exact box_add_nat_smul_of_le (conditional_successor_mono h hG hc) hL p
  · rw [conditional_successor_of_true G (not_imp.1 hc).1, conditional_successor_of_false G (not_imp.1 hc).2]; exact hG.prepend_digit_box_prime_shear h hL

theorem conditional_successor_nonnegative_fixed (hL : IsLocallyUniform L) : IsNonpositiveOnFixedPoints (toRealCoordinates G c L) ∧ IsFixedOverVariable L (toRealCoordinates G c L) :=
  ⟨(conditional_successor_regular h hG).replication_bound L hL, fun g hg ↦ by rw [(conditional_successor_regular h hG).eqv g L hL, hg]⟩

/-- A row shear preserving its two affected terms preserves uniformity and the conditional successor sum of the frame. -/
theorem conditional_sum_eq_of_row_update {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E E' : σ → DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform fun ω α => E α ω) (hU : IsLocallyUniform fun ω α => E' α ω) {a b : σ} (hab : a ≠ b)
    (e : toRealCoordinates G (a ∈ s) (E' a) ⊞₂ toRealCoordinates G (b ∈ s) (E b) =
      toRealCoordinates G (a ∈ s) (E a) ⊞₂ toRealCoordinates G (b ∈ s) (E b))
    (hP : ∀ i ≠ a, E' i = E i) :
      finsetBoxFold univ (fun α => toRealCoordinates G (α ∈ s) (E' α)) =
        finsetBoxFold univ fun α => toRealCoordinates G (α ∈ s) (E α) := by
  have fl : ∀ {F : σ → DigitSampleSpace → _}, (IsLocallyUniform fun ω α ↦ F α ω) →
      IsContainedInFiltrationFlat univ fun α ↦ toRealCoordinates G (α ∈ s) (F α) := fun {F} hF ↦ by
    obtain ⟨C, hC, hm, -⟩ := exists_flat_cone_of_indep_family (x := fun α ↦ toRealCoordinates G (α ∈ s) (F α)) (locally_uniform_pi_iff.1 hF).2
      fun i ↦ conditional_successor_nonnegative_fixed h hG ((locally_uniform_pi_iff.1 hF).1 i)
    exact ⟨C, hC, fun i _ ↦ hm i⟩
  rw [(fl hU).convolution_erase_two (mem_univ a) (mem_univ b) hab,
    (fl hE).convolution_erase_two (mem_univ a) (mem_univ b) hab, hP b hab.symm, e]
  congr 1
  exact finset_box_fold_congr_on fun i hi ↦ by simp at hi; simp [hP i hi.2]

/-- A unit matrix whose off block entries reduce to zero preserves the conditional successor sum of a uniform frame. -/
theorem conditional_sum_eq_of_block_unit_matrix {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → DigitSampleSpace → ZMod (p ^ (j + 1))} (hE : IsLocallyUniform fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, zmodBaseDigit p 0 (M a b) = 0) :
    finsetBoxFold univ (fun α => toRealCoordinates G (α ∈ s) (windowLogLinearForm (M α) E)) =
      finsetBoxFold univ fun α => toRealCoordinates G (α ∈ s) (E α) := by
  have A : ∀ a b, windowLogLinearForm (a + b) E = fun ω ↦ windowLogLinearForm a E ω + windowLogLinearForm b E ω :=
    fun a b ↦ funext fun ω ↦ by simp [windowLogLinearForm, add_mul, sum_add_distrib]
  have S : ∀ t (a : σ → _), windowLogLinearForm (t • a) E = fun ω ↦ t * windowLogLinearForm a E ω :=
    fun t a ↦ funext fun ω ↦ by simp [windowLogLinearForm, Finset.mul_sum, mul_assoc]
  have U : ∀ g : Matrix σ σ _, IsUnit g → IsLocallyUniform fun ω α ↦ windowLogLinearForm (g α) E ω := fun g hg ↦ by
    convert hE.comp (equal_fiber_sizes_of_equiv (Matrix.toLinearEquiv' g hg.invertible).toEquiv) using 1
    rfl
  refine prime_power_matrix_block_induction s (fun g ↦ IsUnit g →
      finsetBoxFold univ (fun α ↦ toRealCoordinates G (α ∈ s) (windowLogLinearForm (g α) E)) =
        finsetBoxFold univ fun α ↦ toRealCoordinates G (α ∈ s) (E α))
    (fun _ ↦ finset_box_fold_congr_on fun α _ ↦ by
      rw [show windowLogLinearForm ((1 : Matrix σ σ _) α) E = E α from funext fun ω ↦ by simp [windowLogLinearForm, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs hM
  · intro g l β ih hn
    have hg : IsUnit g := by simpa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul] using hn
    rw [← ih hg]
    refine finset_box_fold_congr_on fun α _ ↦ ?_
    rcases eq_or_ne α l with rfl | hα
    · rw [Matrix.updateRow_self, S]; exact conditional_successor_unit_invariant h hG β ((locally_uniform_pi_iff.1 (U g hg)).1 _)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' hc ih hn
    have hg : IsUnit g := by rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_self g hll', ← Matrix.isUnit_iff_isUnit_det] at hn
    rw [← ih hg]
    refine conditional_sum_eq_of_row_update h hG s (U g hg) (U _ hn) hll' ?_ fun i hi ↦ by rw [Matrix.updateRow_ne hi]
    rw [Matrix.updateRow_self, A]; exact conditional_successor_mono h hG (c := l ∈ s) (c' := l' ∈ s) (by tauto) _ _ (uniform_pair_of_uniform_frame (U g hg) hll')
  · intro g l l' hll' ih hn
    have hg : IsUnit g := by rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self g hll', ← Matrix.isUnit_iff_isUnit_det] at hn
    rw [← ih hg]
    refine conditional_sum_eq_of_row_update h hG s (U g hg) (U _ hn) hll' ?_ fun i hi ↦ by rw [Matrix.updateRow_ne hi]
    rw [Matrix.updateRow_self, A, S]; exact conditional_successor_prime_shear h hG (uniform_pair_of_uniform_frame (U g hg) hll')

theorem conditional_successor_family_in_flat (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    IsContainedInFiltrationFlat s fun l => toRealCoordinates G (c l) (evalEvenResidueVector (basisImage g l)) :=
  exists_flat_of_indep_fixed_family (basis_coordinates_independent g s) fun i _ ↦ conditional_successor_nonnegative_fixed h hG (eval_even_basis_uniform g i)

theorem selected_successor_sum_reindex (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    selectedSuccessorBasisSum G g s d = finsetBoxFold univ fun α : Fin d => toRealCoordinates G ((π α : ℕ) ∈ s) (evalEvenResidueVector (basisImage g (π α))) := by
  have hr : range d = univ.map (π.toEmbedding.trans Fin.valEmbedding) := by
    rw [← Finset.map_map, Finset.map_univ_equiv]; ext; simp
  rw [selected_successor_sum_eq_conditional, hr, IsContainedInFiltrationFlat.map _ (conditional_successor_family_in_flat h hG g _ (· ∈ s))]
  rfl

/-- Two choices of basis adapted to the same residue submodule give the same successor basis sum. -/
theorem selected_successor_sum_eq_of_adapted {g g' : PrimePowerFinitaryAut p j} {s s' : Finset ℕ} {d : ℕ} {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)}
    (ha : IsAdaptedResidueBasis g s d IndicatorTermIndex) (ha' : IsAdaptedResidueBasis g' s' d IndicatorTermIndex) : selectedSuccessorBasisSum G g' s' d = selectedSuccessorBasisSum G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := exists_matrix_of_finitely_supported_rows ha ha'
  rw [selected_successor_sum_reindex h hG g' s' π, selected_successor_sum_reindex h hG g s 1]
  have key := conditional_sum_eq_of_block_unit_matrix h hG (univ.filter fun α : Fin d ↦ (α : ℕ) ∈ s) (even_basis_family_uniform g Fin.valEmbedding) hM
    (fun a ha b hb' ↦ hb a b (mem_filter.1 ha).2
      fun h' ↦ hb' (mem_filter.2 ⟨mem_univ _, h'⟩))
  refine (finset_box_fold_congr_on fun α _ ↦ ?_).trans (key.trans (finset_box_fold_congr_on fun α _ ↦ ?_))
  · rw [hfr α]; simp only [evalEvenResidueVector, hom_eval_sum]; simp [toRealCoordinates, hπ α]
  · simp [toRealCoordinates]; congr

end DigitFrameOperations

open DigitFrameOperations

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)} {d : ℕ}

include h hG

theorem submodule_lift_eq_adapted_sum {g : PrimePowerFinitaryAut p j} {s} (ha : IsAdaptedResidueBasis g s d IndicatorTermIndex) : submoduleFiltrationLift G IndicatorTermIndex d = selectedSuccessorBasisSum G g s d := by
  rw [submoduleFiltrationLift, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact DigitFrameOperations.selected_successor_sum_eq_of_adapted h hG ha
    (Exists.choose_spec (p := fun constantSetExponent : PrimePowerFinitaryAut p j × Finset ℕ ↦ IsAdaptedResidueBasis constantSetExponent.1 constantSetExponent.2 d IndicatorTermIndex) ⟨(g, s), ha⟩)

end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

namespace DigitFrameOperations

/-- Sends a finite index set to its image in the coordinate space at the given modulus and embedding. -/
abbrev embeddedCoordinateSet (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset RichIndex := s.image fun l ↦ digitCoordinate q (ι l)

theorem coordinate_index_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => digitCoordinate q (ι l) :=
  fun _ _ e ↦ ι.injective (congrArg Prod.snd e)

theorem coordinate_image_disjoint {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (embeddedCoordinateSet q ι s) (embeddedCoordinateSet q ι t) :=
  (disjoint_image (coordinate_index_injective q ι)).2 h

theorem eval_vector_dependsOn_coordinate_image {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (constraintProjection q ι a) (embeddedCoordinateSet q ι s : Set RichIndex) := fun _ _ e ↦
  Finsupp.sum_congr fun l hl ↦ by
    simp only [tensorFunctional]; rw [e _ (mem_coe.2 (mem_image_of_mem _ (h hl)))]

theorem determined_by_restrict_of_depends_on {Γ : Type} {Z : DigitSampleSpace → Γ} {I : Finset RichIndex} (h : DependsOn Z (I : Set RichIndex)) :
    IsDeterminedBy Z (restrictDigitCoordinates I) :=
  fun _ _ e ↦ h fun n hn ↦ congrFun e ⟨n, hn⟩

theorem depends_on_restrict_digit_coordinates (I : Finset RichIndex) : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  fun _ _ e ↦ funext fun n ↦ e n n.2

theorem standard_block_top_eq_full (I : Finset RichIndex) : (DigitBlock.replicatedSupport I).top W = kernelPartitionFiltration W (restrictDigitCoordinates I) := rfl

theorem standard_block_complement_eq (I : Finset RichIndex) : (DigitBlock.replicatedSupport I).negateInput W = digitSupportComplement W I :=
  one_smul _ _

theorem standard_block_support_iff {I : Finset RichIndex} {y : W.M.F} : (DigitBlock.replicatedSupport I).IsFinitelySupportedSubspace y ↔ IsFixedOffCoordinates I y := by
  show IsFixedOffCoordinates I ((1 : DigitRenamingGroup)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem renaming_fixes_coordinate_block {γ : DigitRenamingGroup} {I : Finset RichIndex} (h : Renaming γ.1 I) :
    γ • kernelPartitionFiltration W (restrictDigitCoordinates I) = kernelPartitionFiltration W (restrictDigitCoordinates I) :=
  (DigitBlock.partition_filtration_eq_box_complement ⟨γ, I⟩).symm.trans (congrArg (fun Y ↦ W.F (IndexedPartitionFiltration.F Y)) h.renaming_fixes_coord_and_compl.1)

theorem equivariant_filtration_smul_eval_vector {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) {a : PrimePowerCoordinateModule p j}
    (ha : IsLocallyUniform (constraintProjection _ ι a)) : asymptoticSlope _ ι g • x (constraintProjection _ ι a) = x (constraintProjection _ ι (g.1 a)) := by
  rw [hx _ _ ha, finitary_rename_digit_linear_form ι (two_le_residue_prime p j)]

theorem eval_transformed_basis_vector_uniform (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (l : ℕ) : IsLocallyUniform (constraintProjection _ ι (basisImage g l)) :=
  (locally_uniform_pi_iff.1 (uniform_digit_forms_of_indep_reduction ι (fun _ : Unit ↦ basisImage g l)
    (linearIndependent_unique_iff.2 (reduced_basis_image_ne_zero g l)))).1 ()

theorem transformed_block_top_eq_full (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (l : ℕ) :
    (transformedCoordinateBlock ι g l).top W = kernelPartitionFiltration W (constraintProjection _ ι (basisImage g l)) := by
  have hc := modular_digit_realizes_singleton_block (two_le_residue_prime p j) (ι l)
  rw [DigitBlock.partition_filtration_eq_box_complement]; show asymptoticSlope _ ι g • kernelPartitionFiltration W (restrictDigitCoordinates {digitCoordinate (p ^ (j + 1)) (ι l)}) = _
  rw [(standard_block_top_eq_full (W := W) _).symm.trans (DigitBlock.Is.top hc), smul_partitionFiltration _ (DigitBlock.Is.localExpansion hc),
    ← digit_linear_form_single_one, finitary_rename_digit_linear_form ι (two_le_residue_prime p j)]

private theorem full_coords_eq_list_convolution {K : Type} [Field K] {W : FilteredSubspaceSystem K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → kernelPartitionFiltration W (restrictDigitCoordinates (L.toFinset.image fun l => digitCoordinate q (ι l))) =
      (L.map fun l => kernelPartitionFiltration W (restrictDigitCoordinates {digitCoordinate q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, image_empty, ← partitionFiltration_const (W := W) ()]
    exact partitionFiltration_eq_of_mutual_factor (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    rw [List.toFinset_cons, image_insert, insert_eq, partition_union_eq_box_of_disjoint (disjoint_singleton_left.2 fun hm =>
        (List.nodup_cons.1 hn).1 (List.mem_toFinset.1 ((coordinate_index_injective q ι).mem_finset_image.1 hm))),
      full_coords_eq_list_convolution q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem full_coordinate_image_eq_convolution (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    kernelPartitionFiltration W (restrictDigitCoordinates (embeddedCoordinateSet q ι s)) = finsetBoxFold s fun l => kernelPartitionFiltration W (restrictDigitCoordinates {digitCoordinate q (ι l)}) := by
  have := full_coords_eq_list_convolution (W := W) q ι s.toList s.nodup_toList
  rwa [toList_toFinset] at this

theorem rename_full_coords_eq_basis_convolution (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) :
    asymptoticSlope _ ι g • kernelPartitionFiltration W (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) ι s)) = finsetBoxFold s fun l => kernelPartitionFiltration W (constraintProjection _ ι (basisImage g l)) := by
  rw [full_coordinate_image_eq_convolution, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun l _ ↦ by rw [← transformed_block_top_eq_full, DigitBlock.partition_filtration_eq_box_complement]; rfl

theorem full_range_eq_transformed_basis_sum (ι : ℕ ↪ ℕ) {g : PrimePowerFinitaryAut p j} {d : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) ι d)) =
      finsetBoxFold (range d) fun l => kernelPartitionFiltration W (constraintProjection _ ι (basisImage g l)) := by
  rw [← (renaming_fixes_coordinate_block (W := W) (finitary_renaming_on_prefix_support ι (two_le_residue_prime p j) hg))]
  exact rename_full_coords_eq_basis_convolution ι g (range d)

theorem indicator_signed_model_eq_full_sum (ι : ℕ ↪ ℕ) (g : PrimePowerFinitaryAut p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    assembledFiltration W ι g β = finsetBoxFold s fun l => kernelPartitionFiltration W (constraintProjection _ ι (basisImage g l)) := by
  have e : β.support = s := by ext i; simp [mem_support_iff, hβ]
  rw [assembledFiltration, e]
  refine finset_box_fold_congr_on fun l hl ↦ ?_
  rw [hβ, ite_eq_left hl, transformed_block_top_eq_full]
  simp [realizeFiltration]
  rw [Real.toNNReal_of_nonpos (by norm_num), MetricCone.zero_smul_cone_point, box_zero_right]

variable [W.IsDense]

theorem fixed_nonnegative_pair_with_full {Γ : Type} [Fintype Γ] {E : DigitSampleSpace → Γ} (hE : IsLocallyUniform E) {x : W.M.F}
    (hx : IsNonpositiveOnFixedPoints x ∧ IsFixedOverVariable E x) : IsFixedNonnegativePair E x (kernelPartitionFiltration W E) := by
  obtain ⟨_, -, ind⟩ := exists_uniform_indep_of_local Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_lift_of_slice_tuple_mem_up ind.symm
  have htop : DigitBlock.top W B = kernelPartitionFiltration W E := DigitBlock.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (DigitBlock.replication_bound B).1, ?_, hx.2, htop ▸ partitionFiltration_fixed_by_stabilizer (DigitBlock.Is.localExpansion hB)⟩
  simpa using (replication_bound_box_either_opposite (DigitBlock.opposite_pairs B) ⟨(DigitBlock.replication_bound B).1, (DigitBlock.finitely_supported_top B).1.finite_support_of_local_fixedness⟩
    ⟨(DigitBlock.replication_bound B).2, (DigitBlock.finitely_supported_top B).2.finite_support_of_local_fixedness⟩ hx.1 (DigitBlock.compatible_of_block_supported (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : DigitSampleSpace → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem lower_truncation_uniform (hL : IsLocallyUniform L) : IsLocallyUniform (reducedSubspaceHom p j ∘ L) := by
  convert hL.comp (equal_fiber_sizes_of_surjective_add_hom (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem conditional_successor_is_fixed_pair (hL : IsLocallyUniform L) : IsFixedNonnegativePair L (toRealCoordinates G c L) (toRealCoordinates G c' L) := by
  have hf := conditional_successor_nonnegative_fixed h hG (c := True) hL
  have hg := conditional_successor_nonnegative_fixed h hG (c := False) hL
  have hd : IsFixedNonnegativePair L (prependDigitFiltration G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, by simpa using (hG.prepend_pairings_and_box_nonnegative h hL).2.2 1 1, hf.2, hg.2⟩
  unfold toRealCoordinates; split_ifs
  exacts [fixed_nonnegative_pair_self hf.1 hf.2, hd, hd.symm, fixed_nonnegative_pair_self hg.1 hg.2]

theorem conditional_successor_pairing (hL : IsLocallyUniform L) :
    conePairing (toRealCoordinates G c L) (toRealCoordinates G c' L) = j * windowLogWidth η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.prepend_pairings_and_box_nonnegative h hL).1
  unfold toRealCoordinates; split_ifs <;> simp_all [cone_pairing_self, cone_pairing_comm (G.up _ _), (hG.prepend_digit_pairing_and_norm_sq h hL).2,
    hG.radial_norm_sq_eq_weighted_rank_sum h (lower_truncation_uniform hL)] <;> ring

theorem conditional_successor_pairing_full (hL : IsLocallyUniform L) :
    conePairing (toRealCoordinates G c L) (kernelPartitionFiltration W L) = j * windowLogWidth η + if c then Real.log p else 0 := by
  unfold toRealCoordinates; split_ifs
  · rw [cone_pairing_comm, (hG.prepend_digit_pairing_and_norm_sq h hL).1, add_comm]
  · rw [cone_pairing_comm, (hG.up_filtration_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_constant_add_indicator_range {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

/-- A conditional successor sum is nonnegative and fixed by any coordinate block supporting all selected basis vectors. -/
theorem conditional_sum_nonnegative_and_fixed (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) :
    IsNonpositiveOnFixedPoints (finsetBoxFold s fun i => toRealCoordinates G (c i) (evalEvenResidueVector (basisImage g i))) ∧
      IsFixedOverVariable (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)) (finsetBoxFold s fun i => toRealCoordinates G (c i) (evalEvenResidueVector (basisImage g i))) := by
  have hm := fun i ↦ conditional_successor_nonnegative_fixed h hG (c := c i) (eval_even_basis_uniform g i)
  exact ⟨(indep_convolution_pairing_and_box (basis_coordinates_independent g s)
    fun i _ ↦ fixed_nonnegative_pair_self (hm i).1 (hm i).2).1, (common_fixed_set_is_closed_cone _).1.finsetBoxFold fun i hi ↦
    (hm i).2.mono (determined_by_restrict_of_depends_on (eval_vector_dependsOn_coordinate_image evenIndexEmbedding (ht i hi)))⟩

end DigitFrameOperations

open DigitFrameOperations

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem base_eq_identity_empty_successor_sum (G : PrimePowerFiltration W j) (d : ℕ) : baseFiltrationAtDepth G d = selectedSuccessorBasisSum G 1 ∅ d :=
  finset_box_fold_congr_on fun l _ => by simp

/-- The pairing of two successor sums in the same basis is the base mass plus log p times the size of the selection intersection. -/
private theorem selected_successor_sum_pairing (g : PrimePowerFinitaryAut p j) {s s' : Finset ℕ} (hs : s ⊆ range d) :
    conePairing (selectedSuccessorBasisSum G g s d) (selectedSuccessorBasisSum G g s' d) = d * (j * windowLogWidth η) + (s ∩ s').card * Real.log p := by
  rw [selected_successor_sum_eq_conditional, selected_successor_sum_eq_conditional, (indep_convolution_pairing_and_box (basis_coordinates_independent g _)
      fun i _ ↦ conditional_successor_is_fixed_pair h hG (c := i ∈ s) (c' := i ∈ s') (eval_even_basis_uniform g i)).2.1,
    ← sum_constant_add_indicator_range (inter_subset_left.trans hs)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [conditional_successor_pairing h hG (eval_even_basis_uniform g i)]
  simp [mem_inter]

theorem DigitFrameOperations.base_eq_empty_successor_sum {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) : baseFiltrationAtDepth G d = selectedSuccessorBasisSum G g ∅ d := by
  rw [base_eq_identity_empty_successor_sum, ← submodule_lift_eq_adapted_sum h hG (empty_adapted_basis_for_bot (identity_aut_supported_in_range d)), submodule_lift_eq_adapted_sum h hG (empty_adapted_basis_for_bot hg)]

theorem submodule_lift_bot_eq_base : submoduleFiltrationLift G ⊥ d = baseFiltrationAtDepth G d :=
  (submodule_lift_eq_adapted_sum h hG (empty_adapted_basis_for_bot (identity_aut_supported_in_range d))).trans (base_eq_identity_empty_successor_sum G d).symm

theorem submodule_lift_succ_eq_box_up (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) :
    submoduleFiltrationLift G IndicatorTermIndex (d + 1) = submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ G.up (j + 1) (evalEvenResidueVector (residueBasisVector d)) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_residue_basis hB
  rw [submodule_lift_eq_adapted_sum h hG (hA.mono d.le_succ), submodule_lift_eq_adapted_sum h hG hA, selected_successor_sum_eq_conditional, selected_successor_sum_eq_conditional, range_add_one,
    (conditional_successor_family_in_flat h hG g (insert d (range d)) (· ∈ s)).insert_min_preserves_threshold_weights (by simp), cone_box_comm]
  have hd : d ∉ s := fun hs ↦ by simpa using hA.2.1 hs
  rw [conditional_successor_of_false G hd, show basisImage g d = residueBasisVector d from hA.1.1 d le_rfl]

/-- A supported submodule lift is nonnegative, fixed by the range coordinates, and has nonnegative pairing with the prescribed test filtrations. -/
theorem submodule_lift_nonnegative_fixed_pairing (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) :
    IsNonpositiveOnFixedPoints (submoduleFiltrationLift G IndicatorTermIndex d) ∧ IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) (submoduleFiltrationLift G IndicatorTermIndex d) ∧
      ∀ u, IsFixedOverFiniteDigits u → 0 ≤ conePairing (submoduleFiltrationLift G IndicatorTermIndex d) u := by
  obtain ⟨g, s, hA⟩ := exists_adapted_residue_basis hB
  rw [submodule_lift_eq_adapted_sum h hG hA, selected_successor_sum_eq_conditional]
  refine (conditional_sum_nonnegative_and_fixed h hG g _ (· ∈ s) fun i hi ↦ hA.1.2 i (mem_range.1 hi)).imp_right fun hF ↦ ⟨hF, fun u hu ↦ ?_⟩
  rw [cone_pairing_comm]
  refine (Finset.sum_nonneg fun i _ ↦ ?_).trans (pairing_finset_box_fold u _ _)
  rw [cone_pairing_comm]
  exact pairing_invariant_nonneg_of_self_le (conditional_successor_regular h hG) (conditional_successor_mono h hG id) (eval_even_basis_uniform g i) hu

/-- A supported change of basis transports the filtration lift according to its action on the residue submodule. -/
theorem submodule_filtration_lift_equivariant (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d)
    (hB' : ∀ a, reduceFinsuppModPrime a ∈ IndicatorTermIndex ↔ reduceFinsuppModPrime (g.1 a) ∈ otherResidueSubmodule) : asymptoticSlope _ evenIndexEmbedding g • submoduleFiltrationLift G IndicatorTermIndex d = submoduleFiltrationLift G otherResidueSubmodule d := by
  obtain ⟨g₀, s, hA⟩ := exists_adapted_residue_basis hB
  rw [submodule_lift_eq_adapted_sum h hG hA, submodule_lift_eq_adapted_sum h hG (hA.move hg hB'), selected_successor_sum_eq_conditional, selected_successor_sum_eq_conditional, smul_finset_box_fold]
  exact finset_box_fold_congr_on fun i _ ↦ equivariant_filtration_smul_eval_vector (conditional_successor_regular h hG).eqv evenIndexEmbedding g (eval_even_basis_uniform g₀ i)

/-- Pairing submodule lifts measures the dimension of the meet, and their convolution obeys the join and meet identity. -/
theorem submodule_lift_pairing_and_modularity (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d) : conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (submoduleFiltrationLift G otherResidueSubmodule d) =
    d * (j * windowLogWidth η) + Module.finrank (ZMod p) (IndicatorTermIndex ⊓ otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)) * Real.log p ∧
    submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d = submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) d ⊞₂ submoduleFiltrationLift G (IndicatorTermIndex ⊓ otherResidueSubmodule) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := exists_common_adapted_residue_basis hB hB'
  rw [submodule_lift_eq_adapted_sum h hG h1, submodule_lift_eq_adapted_sum h hG h2, submodule_lift_eq_adapted_sum h hG h3, submodule_lift_eq_adapted_sum h hG h4, h4.finrank_eq_adapted_index_card]
  refine ⟨selected_successor_sum_pairing h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) ↦ (indep_convolution_pairing_and_box (basis_coordinates_independent g (.range d))
    fun i _ ↦ conditional_successor_is_fixed_pair h hG (c := i ∈ s) (c' := i ∈ s') (eval_even_basis_uniform g i)).2.2
  simp only [selected_successor_sum_eq_conditional]
  rw [P, P]
  refine finset_box_fold_congr_on fun i _ ↦ ?_
  unfold toRealCoordinates
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, cone_box_comm]

theorem DigitFrameOperations.submodule_lift_pairing_full_eq_extension (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) :
    conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))) = conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (fullRangeFiltrationLift G d) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_residue_basis hB
  rw [show fullRangeFiltrationLift G d = submoduleFiltrationLift G (residueCoordinateRange p d) d from rfl, submodule_lift_eq_adapted_sum h hG hA, submodule_lift_eq_adapted_sum h hG (range_adapted_basis_for_full hA.1),
    selected_successor_sum_pairing h hG g hA.2.1, full_range_eq_transformed_basis_sum evenIndexEmbedding hA.1, selected_successor_sum_eq_conditional,
    (indep_convolution_pairing_and_box (basis_coordinates_independent g _) fun i _ ↦
      fixed_nonnegative_pair_with_full (eval_even_basis_uniform g i) (conditional_successor_nonnegative_fixed h hG (eval_even_basis_uniform g i))).2.1,
    inter_eq_left.2 hA.2.1, ← sum_constant_add_indicator_range hA.2.1]
  exact sum_congr rfl fun i _ ↦ conditional_successor_pairing_full h hG (eval_even_basis_uniform g i)

theorem submodule_lift_pairing_up_vector (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0)
    (hVectorSupportBound : a.support ⊆ range d) : conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (G.up (j + 1) (evalEvenResidueVector a)) = j * windowLogWidth η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_containing_vector hB ha hVectorSupportBound
  rw [submodule_lift_eq_adapted_sum h hG hA, selected_successor_sum_eq_conditional, ← hga, ← conditional_successor_of_false G (notMem_empty i),
    (pairing_and_box_convolution_at_mem (basis_coordinates_independent g _)
      (fun k _ ↦ conditional_successor_nonnegative_fixed h hG (eval_even_basis_uniform g k)) (mem_range.2 hi)
      (conditional_successor_is_fixed_pair h hG (eval_even_basis_uniform g i))).1,
    conditional_successor_pairing h hG (eval_even_basis_uniform g i)]
  simp



end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j d : ℕ}
  [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {g : PrimePowerFinitaryAut p j} {i : ℕ} {t : Finset ℕ} {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)}
namespace DigitFrameOperations
theorem odd_residue_coord_not_mem_even_range {q : ℕ} (l : ℕ) : digitCoordinate q (oddIndexEmbedding l) ∉ prefixDigitCoordinates q evenIndexEmbedding d := fun hm ↦ by
  obtain ⟨m, -, e⟩ := mem_image.1 hm
  have : 2 * m = 2 * l + 1 := congrArg Prod.snd e
  omega
open Finset in
omit [Fact p.Prime] in
theorem range_shear_even_and_odd_vector {σ : DigitRenamingGroup} (hs : IsPrimePowerRangeShear p j d σ) {a : PrimePowerCoordinateModule p j} (ha : a.support ⊆ range d) :
    renameDigits σ (evalEvenResidueVector a) = (fun ω ↦ evalEvenResidueVector a ω + constraintProjection _ oddIndexEmbedding a ω) ∧ renameDigits σ (constraintProjection _ oddIndexEmbedding a) = constraintProjection _ oddIndexEmbedding a := by
  refine ⟨funext fun ω ↦ ?_, funext fun ω ↦ ?_⟩ <;>
    simp only [renameDigits, constraintProjection, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl ↦ congrArg (a l * ·) ?_
  exacts [congrFun (hs.2 l (mem_range.1 (ha hl))).1 ω,
    congrFun (hs.2 l (mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem even_basis_vector_indep_of_coord_block {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (evalEvenResidueVector (residueBasisVector a : PrimePowerCoordinateModule p j)) (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)) :=
  indep_of_disjoint_coordinate_support (eval_vector_dependsOn_coordinate_image evenIndexEmbedding Finsupp.support_single_subset) (depends_on_restrict_digit_coordinates _)
    (coordinate_image_disjoint (Finset.disjoint_singleton_left.2 ha))
theorem supported_compatible_with_block_inverse [W.IsDense] {I : Finset RichIndex} {y : W.M.F} (hy : IsFixedOffCoordinates I y) :
    MetricCone.FlatLocus (digitSupportComplement W I) (kernelPartitionFiltration W (restrictDigitCoordinates I)) y := by
  have hk := DigitBlock.compatible_of_block_supported (W := W) (standard_block_support_iff.2 hy)
  rw [standard_block_top_eq_full, standard_block_complement_eq] at hk
  exact ((partition_and_support_complement_opposite I).is_split_along_iff_flat_locus.1 hk).symm
theorem box_assoc_coordinate_complement [W.IsDense] {I : Finset RichIndex} {x y : W.M.F} (hx : IsFixedOffCoordinates I x)
    (hy : IsFixedOffCoordinates I y) : x ⊞₂ (y ⊞₂ digitSupportComplement W I) = x ⊞₂ y ⊞₂ digitSupportComplement W I :=
  (FlatLocus.box_assoc_on_compatible_points (partition_and_support_complement_opposite I).symm (supported_compatible_with_block_inverse hx) (supported_compatible_with_block_inverse hy)).symm
open Finset in
theorem coordinate_complement_eq_erase_box_neg {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {i : ℕ} (hi : i < d) : (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W =
    finsetBoxFold ((range d).erase i) (fun i' ↦ kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i'))) ⊞₂
      digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)} : Finset RichIndex)
      (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding ((range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, embeddedCoordinateSet, mem_image]
    rintro ⟨a, ha, e⟩
    exact (mem_erase.1 ha).1 (evenIndexEmbedding.injective (by simpa [digitCoordinate] using congrArg Prod.snd e))
  have hSquaredNormDecomposition : ({digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)} : Finset RichIndex) ∪
      embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding ((range d).erase i) = prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d := by
    rw [← Finset.insert_eq, prefixDigitCoordinates]
    conv_rhs => rw [← insert_erase (mem_range.2 hi)]
    rw [Finset.image_insert]
  show (asymptoticSlope _ evenIndexEmbedding g) • digitSupportComplement W {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)} = _
  rw [complement_eq_partition_box_union hdis, hSquaredNormDecomposition, smul_box_eq, rename_full_coords_eq_basis_convolution]
  exact congrArg _ (SpecialFiberModel.smul_complement_of_supported_renaming (finitary_renaming_on_prefix_support evenIndexEmbedding hq hg))
/-- Convolves the sparse basis sum omitting the pivot, the standard tail complements, and the coordinate complement of the support. -/
private def sparseKernelFiltration (D : SingleDigitFiltrationSystem W) (η l : ℝ) (G : PrimePowerFiltration W j) (g : PrimePowerFinitaryAut p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (finsetBoxFold t (fun a ↦ toRealCoordinates G (a ≠ i) (evalEvenResidueVector (basisImage g a))) ⊞₂ finsetBoxFold t fun a ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 a))) ⊞₂
    digitSupportComplement W (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)
omit h hG in
theorem shear_compatible_of_even_support {β : ℕ →₀ ℝ} {u : W.M.F} (hu : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) u)
    (hs : ∀ σ, IsPrimePowerRangeShear p j d σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂ assembledFiltration W oddIndexEmbedding g β) :
    IsShearCompatible d g β u :=
  ⟨⟨_, hu, odd_residue_coord_not_mem_even_range⟩, hu.pairwise_split, hs⟩
include h hG
open Finset in
theorem shear_compatible_single_coordinate (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsShearCompatible d g (Finsupp.single i 1) (toRealCoordinates G c (evalEvenResidueVector (basisImage g i))) ∧
      conePairing (baseFiltrationAtDepth G d) (toRealCoordinates G c (evalEvenResidueVector (basisImage g i))) = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := eval_transformed_basis_vector_uniform evenIndexEmbedding g i
  have halfPlusError (ι) : assembledFiltration W ι g (.single i 1) = kernelPartitionFiltration W (constraintProjection _ ι (basisImage g i)) := by
    rw [indicator_signed_model_eq_full_sum ι g (s := {i}) fun k ↦ by simp [Finsupp.single_apply, eq_comm],
      finset_box_fold_singleton]
  have e (y) (hy : IsFixedNonnegativePair (evalEvenResidueVector (basisImage g i)) (toRealCoordinates G (i ∈ (∅ : Finset ℕ)) (evalEvenResidueVector (basisImage g i))) y) :
      conePairing (baseFiltrationAtDepth G d) y = conePairing (toRealCoordinates G (i ∈ (∅ : Finset ℕ)) (evalEvenResidueVector (basisImage g i))) y := by
    rw [base_eq_empty_successor_sum h hG hg, selected_successor_sum_eq_conditional]
    exact (pairing_and_box_convolution_at_mem (Z := fun l ↦ evalEvenResidueVector (basisImage g l)) (basis_coordinates_independent g _)
      (fun l _ ↦ conditional_successor_nonnegative_fixed (c := l ∈ (∅ : Finset ℕ)) h hG (eval_transformed_basis_vector_uniform evenIndexEmbedding g l))
      (mem_range.2 hi) hy).1
  refine ⟨shear_compatible_of_even_support ((conditional_successor_nonnegative_fixed h hG hL).2.fixed_off_of_depends_on (digit_linear_form_depends_on_prefix evenIndexEmbedding sup)) fun σ hs ↦ ?_, ?_⟩
  · have := range_shear_even_and_odd_vector hs sup
    rw [halfPlusError, smul_box_eq, (conditional_successor_regular (c := c) h hG).eqv σ _ hL, smul_partitionFiltration σ (eval_transformed_basis_vector_uniform oddIndexEmbedding g i).1, this.1,
      this.2]
    exact conditional_successor_le_full h hG _ _ (locally_uniform_pair_iff.2 ⟨hL, eval_transformed_basis_vector_uniform oddIndexEmbedding g i, indep_of_disjoint_coordinate_support
      (digit_linear_form_depends_on_prefix evenIndexEmbedding sup) (digit_linear_form_depends_on_prefix oddIndexEmbedding sup) (Finset.disjoint_right.2 fun _ hn ↦
        let ⟨l, _, e⟩ := mem_image.1 hn; e ▸ odd_residue_coord_not_mem_even_range l)⟩)
  · rw [halfPlusError, e _ (conditional_successor_is_fixed_pair h hG hL), e _ (fixed_nonnegative_pair_with_full hL (conditional_successor_nonnegative_fixed h hG hL))]
    simp [conditional_successor_pairing h hG hL, conditional_successor_pairing_full h hG hL]
/-- Conditional sums on a supported basis are shear compatible and attain the base pairing of the indicator coefficients. -/
theorem conditional_sum_shear_matched (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ range d) {β : ℕ →₀ ℝ} (hb : ∀ i, β i = if i ∈ s then 1 else 0) :
    IsShearCompatible d g β (finsetBoxFold s fun i ↦ toRealCoordinates G (c i) (evalEvenResidueVector (basisImage g i))) ∧
      conePairing (baseFiltrationAtDepth G d) (finsetBoxFold s fun i ↦ toRealCoordinates G (c i) (evalEvenResidueVector (basisImage g i))) = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hb, single_apply]
  clear hb
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : assembledFiltration W ι g 0 = 0 := finset_box_fold_empty _
    rw [sum_empty, finset_box_fold_empty, t0]
    exact ⟨shear_compatible_of_even_support (fixed_off_is_closed_cone _).1.zero fun σ _ ↦ by rw [t0, box_zero_left, digit_smul_zero], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨H1, H2⟩ := insert_subset_iff.1 hs
    obtain ⟨P0, E0⟩ := shear_compatible_single_coordinate h hG hg (mem_range.1 H1) (c a)
    obtain ⟨P1, E1⟩ := ih H2
    rw [sum_insert ha, (conditional_successor_family_in_flat h hG g _ c).insert_min_preserves_threshold_weights ha]
    exact (shear_compatible_box h hG hg (by simpa using H1) (support_finsetSum.trans
      (biUnion_subset.2 fun i hi ↦ by simpa using H2 hi)) P0 P1 E0 E1).imp_right And.left
/-- A supported submodule lift is shear compatible at every larger cutoff and has the same base pairing as its indicator model. -/
theorem submodule_lift_shear_match_at_larger_cut {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)} (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {β : ℕ →₀ ℝ}
    (hb : ∀ i, β i = if i ∈ range d then 1 else 0) :
    IsShearCompatible d g β (submoduleFiltrationLift G IndicatorTermIndex d) ∧ conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d) = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) := by
  obtain ⟨g', s, ha⟩ := exists_adapted_residue_basis (j := j) hB
  have halfPlusError (ι) : assembledFiltration W ι g' β = assembledFiltration W ι g β := by
    rw [indicator_signed_model_eq_full_sum ι g' hb, indicator_signed_model_eq_full_sum ι g hb, ← full_range_eq_transformed_basis_sum ι ha.1, ← full_range_eq_transformed_basis_sum ι hg]
  obtain ⟨hp, e⟩ := conditional_sum_shear_matched h hG ha.1 (· ∈ s) Finset.Subset.rfl hb
  rw [submodule_lift_eq_adapted_sum h hG ha, selected_successor_sum_eq_conditional]
  refine ⟨?_, e.trans (by rw [halfPlusError])⟩
  unfold IsShearCompatible at hp ⊢
  rwa [← halfPlusError]
theorem tail_complement_nonnegative_fixed {L : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform L) :
    IsNonpositiveOnFixedPoints (tailComplementFiltration D η l j L) ∧ IsFixedOverVariable L (tailComplementFiltration D η l j L) :=
  ⟨(hG.tail_complement_filtration_regular h).replication_bound L hL, Eqv.idempotent_fixes_image (hG.tail_complement_filtration_regular h).eqv hL⟩
theorem successor_tail_is_fixed_pair {L : DigitSampleSpace → ZMod (p ^ (j + 1))} (hL : IsLocallyUniform L) : IsFixedNonnegativePair L (prependDigitFiltration G L) (tailComplementFiltration D η l j L) :=
  ⟨(hG.successor_filtration_regular h).replication_bound L hL, (tail_complement_nonnegative_fixed h hG hL).1,
    by rw [hG.prepend_box_tail_complement_eq_full h hL]; exact partitionFiltration_is_equivariant_family.replication_bound L hL, Eqv.idempotent_fixes_image (hG.successor_filtration_regular h).eqv hL,
    (tail_complement_nonnegative_fixed h hG hL).2⟩
/-- The tail complement sum over selected basis vectors is nonnegative and fixed by any coordinate block supporting those vectors. -/
theorem tail_complement_sum_nonnegative_fixed (g : PrimePowerFinitaryAut p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) :
    IsNonpositiveOnFixedPoints (finsetBoxFold s fun i ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) ∧
      IsFixedOverVariable (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)) (finsetBoxFold s fun i ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) :=
  ⟨(indep_convolution_pairing_and_box (basis_coordinates_independent g s) fun i _ ↦ IsFixedNonnegativePair.symm (successor_tail_is_fixed_pair h hG (eval_even_basis_uniform g i))).1,
    IsBoxCone.finsetBoxFold (fixed_over_variable_is_closed_cone _).1 fun i hi ↦
      IsFixedOverVariable.mono (tail_complement_nonnegative_fixed h hG (eval_even_basis_uniform g i)).2 (determined_by_restrict_of_depends_on (eval_vector_dependsOn_coordinate_image evenIndexEmbedding (ht i hi)))⟩
theorem full_range_lift_eq_successor_basis_sum (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    fullRangeFiltrationLift G d = finsetBoxFold (range d) fun i ↦ prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) := by
  rw [fullRangeFiltrationLift, submodule_lift_eq_adapted_sum h hG (range_adapted_basis_for_full hg), selected_successor_sum_eq_conditional]
  exact finset_box_fold_congr_on fun i hi ↦ congrFun (conditional_successor_of_true G hi) _
theorem full_range_lift_box_tails_eq_full (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    fullRangeFiltrationLift G d ⊞₂ finsetBoxFold (range d) (fun i ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) =
      kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
  rw [full_range_lift_eq_successor_basis_sum h hG hg, full_range_eq_transformed_basis_sum evenIndexEmbedding hg,
    (indep_convolution_pairing_and_box (basis_coordinates_independent g _) fun i _ ↦ successor_tail_is_fixed_pair h hG (eval_even_basis_uniform g i)).2.2]
  exact finset_box_fold_congr_on fun i _ ↦ hG.prepend_box_tail_complement_eq_full h (eval_even_basis_uniform g i)
theorem submodule_lift_supported_even_range {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)} (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) :
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) (submoduleFiltrationLift G IndicatorTermIndex d) :=
  IsFixedOverVariable.fixed_off_of_depends_on (submodule_lift_nonnegative_fixed_pairing h hG hB).2.1 (depends_on_restrict_digit_coordinates _)
private theorem sparse_kernel_sums_fixed_by_support (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i}) :
    IsFixedOverVariable (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)) (finsetBoxFold t fun m ↦ toRealCoordinates G (m ≠ i) (evalEvenResidueVector (basisImage g m))) ∧
      IsFixedOverVariable (restrictDigitCoordinates (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)) (finsetBoxFold t fun m ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 m))) :=
  ⟨(conditional_sum_nonnegative_and_fixed h hG g t (fun m ↦ m ≠ i) fun m hm ↦
      (hsupp m).trans (insert_subset hm (singleton_subset_iff.2 hi))).2,
    (tail_complement_sum_nonnegative_fixed h hG 1 t (t := t) fun m hm ↦
      support_single_subset.trans (singleton_subset_iff.2 hm)).2⟩
private theorem sparse_kernel_insert_fixed_eq (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : basisImage g a = residueBasisVector a) : sparseKernelFiltration D η l G g i (insert a t) = sparseKernelFiltration D η l G g i t := by
  have hai : a ≠ i := fun e ↦ ha (e ▸ hi)
  obtain ⟨hC, hT⟩ := sparse_kernel_sums_fixed_by_support h hG hi hsupp
  have hu : IsLocallyUniform (evalEvenResidueVector (residueBasisVector a : PrimePowerCoordinateModule p j)) := eval_even_basis_uniform 1 a
  have hF : kernelPartitionFiltration W (evalEvenResidueVector (residueBasisVector a : PrimePowerCoordinateModule p j)) = kernelPartitionFiltration W (restrictDigitCoordinates {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding a)}) := by
    have e := transformed_block_top_eq_full (W := W) evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) a
    rwa [show transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) a = DigitBlock.replicatedSupport {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding a)} by
      unfold transformedCoordinateBlock DigitBlock.replicatedSupport; rw [map_one], standard_block_top_eq_full, eq_comm] at e
  have hdis : Disjoint (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t) {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding a)} :=
    disjoint_singleton_right.2 fun hm ↦ ha ((coordinate_index_injective _ _).mem_finset_image.1 hm)
  have hsub : embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t ⊆ embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding (insert a t) :=
    image_subset_image (subset_insert a t)
  have hf := hG.successor_filtration_regular h
  unfold sparseKernelFiltration
  rw [(conditional_successor_family_in_flat h hG g (insert a t) (· ≠ i)).insert_min_preserves_threshold_weights ha, conditional_successor_of_true G hai, hfr,
    (exists_flat_of_indep_fixed_family (basis_coordinates_independent 1 (insert a t))
      fun m _ ↦ tail_complement_nonnegative_fixed h hG (eval_even_basis_uniform 1 m)).insert_min_preserves_threshold_weights ha, show basisImage (1 : PrimePowerFinitaryAut p j) a = residueBasisVector a from rfl,
    complement_eq_partition_box_union hdis,
    show embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t ∪ {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding a)} = embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding (insert a t) by
      rw [embeddedCoordinateSet, embeddedCoordinateSet, image_insert, union_comm, ← insert_eq],
    box_assoc_coordinate_complement ((fixed_off_is_closed_cone _).1.box _ ((hC.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)).mono hsub) _
      ((hT.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)).mono hsub)) (by
      rw [← hF]
      exact (partitionFiltration_is_equivariant_family.eqv.idempotent_fixes_image hu).fixed_off_of_depends_on (eval_vector_dependsOn_coordinate_image evenIndexEmbedding (support_single_subset.trans
        (singleton_subset_iff.2 (mem_insert_self a t)))))]
  congr 1
  rw [(box_product_identities_of_indep (even_basis_vector_indep_of_coord_block ha) (hf.replication_bound _ hu) (tail_complement_nonnegative_fixed h hG hu).1
      (by rw [hG.prepend_box_tail_complement_eq_full h hu]; exact partitionFiltration_is_equivariant_family.replication_bound _ hu)
      (hf.eqv.idempotent_fixes_image hu) (tail_complement_nonnegative_fixed h hG hu).2 hC hT).2.2, hG.prepend_box_tail_complement_eq_full h hu, hF, cone_box_comm]open Finset
private theorem sparse_kernel_union_fixed_eq (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, basisImage g m = residueBasisVector m) (u : Finset ℕ) (hu : Disjoint u t) :
    sparseKernelFiltration D η l G g i (t ∪ u) = sparseKernelFiltration D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := disjoint_left.1 hu (mem_insert_self a u)
    rw [union_insert, sparse_kernel_insert_fixed_eq h hG (mem_union_left u hi) hsupp
      (fun hm ↦ (mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (disjoint_of_subset_left (subset_insert a u) hu)]
/-- A functional kernel represented by an adapted sparse basis gives the sparse kernel filtration at any cutoff containing its support. -/
private theorem truncated_dual_kernel_eq_sparse_model {φ : DigitCovector p} (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, basisImage g m = residueBasisVector m)
    (hVectorSupportBound : ∀ d, t ⊆ range d →
      IsAdaptedResidueBasis g ((range d).erase i) d (LinearMap.ker φ ⊓ residueCoordinateRange p d))
    {d : ℕ} (ht : t ⊆ range d) : truncatedDualKernelFiltration D η l G 1 φ d = sparseKernelFiltration D η l G g i t := by
  have hz : submoduleFiltrationLift G (LinearMap.ker φ ⊓ residueCoordinateRange p d) d =
      finsetBoxFold (range d) fun a ↦ toRealCoordinates G (a ≠ i) (evalEvenResidueVector (basisImage g a)) := by
    rw [submodule_lift_eq_adapted_sum h hG (hVectorSupportBound d ht), selected_successor_sum_eq_conditional]
    refine finset_box_fold_congr_on fun m hm ↦ ?_
    by_cases e : m = i
    · rw [conditional_successor_of_false G (by simp [e]), conditional_successor_of_false G (by simp [e])]
    · rw [conditional_successor_of_true G (mem_erase.2 ⟨e, hm⟩), conditional_successor_of_true G e]
  have hy : truncatedDualKernelFiltration D η l G 1 φ d = sparseKernelFiltration D η l G g i (range d) := by
    show submoduleFiltrationLift G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [box_assoc_coordinate_complement (submodule_lift_supported_even_range h hG inf_le_right)
      ((sparse_kernel_sums_fixed_by_support h hG (ht hi) hsupp).2.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)), hz]
    rfl
  rw [hy, ← union_sdiff_of_subset ht, sparse_kernel_union_fixed_eq h hG hi hsupp hoff _ sdiff_disjoint]
end DigitFrameOperations
open DigitFrameOperations Finset
include h hG
theorem base_pairing_submodule_box_add (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d) :
    conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d) = conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d) + conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G otherResidueSubmodule d) := by
  have u (B) (hB : B ≤ residueCoordinateRange p d) := submodule_lift_shear_match_at_larger_cut h hG hB (identity_aut_supported_in_range d) (β := indicator (range d) fun _ _ ↦ 1) fun i ↦ by simp [indicator_apply]
  exact (shear_compatible_box h hG (identity_aut_supported_in_range d) (support_indicator_subset _ _) (support_indicator_subset _ _) (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem submodule_lift_has_uniform_tails {d₀ : ℕ} (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) : IsNonnegSquareIntegrable (baseFiltrationAtDepth G) (submoduleFiltrationLift G IndicatorTermIndex) := by
  refine uniform_slope_tails_of_eventually_law (y := submoduleFiltrationLift G IndicatorTermIndex d₀) (y' := baseFiltrationAtDepth G d₀) ((eventually_ge_atTop d₀).mono fun d hd ↦ ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hComparisonWitness := hB.trans (residue_coordinate_range_mono hd)
    have hw := conditional_successor_nonnegative_fixed (c := False) (L := evalEvenResidueVector (residueBasisVector d)) h hG (eval_even_vector_uniform_of_reduction_ne (by simp [reduce_residue_basis_vector]))
    rw [conditional_successor_of_false G not_false] at hw
    have hLiftFixedByCoordinates := (submodule_lift_nonnegative_fixed_pairing h hG hComparisonWitness).2.1
    have hBaseFixedByRange := (submodule_lift_nonnegative_fixed_pairing h hG (bot_le (a := residueCoordinateRange p d))).2.1
    rw [submodule_lift_succ_eq_box_up h hG hComparisonWitness, ← submodule_lift_bot_eq_base h hG, submodule_lift_succ_eq_box_up h hG bot_le, slope_gap_law_box_of_pairing_additive _ _ _ (by
      rw [pairing_eq_zero_of_indep (even_basis_vector_indep_of_coord_block (by simp)) hw.1 hw.2 hLiftFixedByCoordinates, pairing_eq_zero_of_indep (even_basis_vector_indep_of_coord_block (by simp)) hw.1 hw.2 hBaseFixedByRange,
        pairing_eq_zero_of_indep (even_basis_vector_indep_of_coord_block (by simp)) hw.1 hw.2 ((fixed_over_variable_is_closed_cone _).1.box _ hLiftFixedByCoordinates _ hBaseFixedByRange), add_zero]),
      submodule_lift_bot_eq_base h hG, ih]
theorem erased_basis_sum_has_uniform_tails (g : PrimePowerFinitaryAut p j) (i : ℕ) : IsNonnegSquareIntegrable (baseFiltrationAtDepth G) fun d => basisFiltrationSum G g ((range d).erase i) := by
  apply uniform_slope_tails_of_eventually_law
  filter_upwards [eventually_base_fixed_and_eq_basis_sum h hG g, eventually_gt_atTop i] with d hd hi
  have fl : IsContainedInFiltrationFlat (range d) fun l ↦ G.up (j + 1) (evalEvenResidueVector (basisImage g l)) :=
    conditional_successor_family_in_flat h hG g _ fun _ ↦ False
  rw [hd.2, basisFiltrationSum, basisFiltrationSum, fl.erase (mem_range.2 hi)]
  simpa using slope_gap_law_box_of_pairing_additive _ 0 _ (by simp)
/-- The full extension opposite is nonnegative, supported on the even block, and compatible with larger cutoff lifts and lifted vectors. -/
theorem full_extension_opposite_properties {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    ValuedFiltration.IsOppositeFiltration (fullRangeFiltrationLift G d) (fullExtensionOpposite D η l g d) ∧ IsNonpositiveOnFixedPoints (fullExtensionOpposite D η l g d) ∧
    IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) (fullExtensionOpposite D η l g d) ∧
    (∀ IndicatorTermIndex d', IndicatorTermIndex ≤ residueCoordinateRange p d → d ≤ d' → ValuedFiltration.IsSplitAlongFiltration (fullRangeFiltrationLift G d) (fullExtensionOpposite D η l g d) (submoduleFiltrationLift G IndicatorTermIndex d')) ∧
    ∀ a : PrimePowerCoordinateModule p j, reduceFinsuppModPrime a ≠ 0 → a.support ⊆ range d →
      ValuedFiltration.IsSplitAlongFiltration (fullRangeFiltrationLift G d) (fullExtensionOpposite D η l g d) (G.up (j + 1) (evalEvenResidueVector a)) := by
  obtain ⟨hTailSumNonnegative, hTailSumFixed⟩ :=
    tail_complement_sum_nonnegative_fixed h hG g (range d) fun i hi ↦ hg.2 i (mem_range.1 hi)
  have hFullLiftNonnegativeSupported : IsNonpositiveOnFixedPoints (fullRangeFiltrationLift G d) ∧ (DigitBlock.replicatedSupport (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)).IsFinitelySupportedSubspace (fullRangeFiltrationLift G d) :=
    ⟨(submodule_lift_nonnegative_fixed_pairing h hG le_rfl).1, standard_block_support_iff.2 (submodule_lift_supported_even_range h hG le_rfl)⟩
  have hc := complementPair hFullLiftNonnegativeSupported ⟨hTailSumNonnegative, standard_block_support_iff.2 (hTailSumFixed.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _))⟩
    (by rw [standard_block_top_eq_full]; exact full_range_lift_box_tails_eq_full h hG hg)
  rw [standard_block_complement_eq, standard_block_top_eq_full] at hc; obtain ⟨hPreservedCondition, hN, hon, hAllSublatticeElementsSplit⟩ := hc
  refine ⟨hPreservedCondition, hN, standard_block_support_iff.1 hon, fun IndicatorTermIndex d' hB hd ↦ ?_, fun a ha hs ↦ ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (hAllSublatticeElementsSplit _ (standard_block_support_iff.2 (submodule_lift_supported_even_range h hG hB))).2 (by
        rw [submodule_lift_pairing_full_eq_extension h hG hB]; linarith [(submodule_lift_nonnegative_fixed_pairing h hG hB).2.2 _ ⟨_, hTailSumFixed⟩])
    | succ n hn ih =>
      rw [submodule_lift_succ_eq_box_up h hG (hB.trans (residue_coordinate_range_mono hn))]
      exact hPreservedCondition.is_split_along_box ih (away_compatible_with_opposite hPreservedCondition hFullLiftNonnegativeSupported ⟨hN, hon⟩ (by
        have hU : IsLocallyUniform (evalEvenResidueVector (residueBasisVector (p := p) (j := j) n)) :=
          eval_even_vector_uniform_of_reduction_ne (by rw [reduce_residue_basis_vector]; exact single_ne_zero.2 one_ne_zero)
        refine IsFixedOverVariable.complCoordPartition (Eqv.idempotent_fixes_image (hG.up_filtration_properties h j.le_succ).1.eqv hU)
          (DigitProbabilityLemmas.local_off_block_of_disjoint_support ?_ (eval_vector_dependsOn_coordinate_image evenIndexEmbedding (s := {n}) ?_))
        · simp only [prefixDigitCoordinates, embeddedCoordinateSet, disjoint_left, mem_image, mem_range,
            mem_singleton]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
          have := evenIndexEmbedding.injective (by simpa [digitCoordinate] using congrArg Prod.snd e)
          omega
        · rw [residueBasisVector]; exact support_single_subset)).1
  obtain ⟨g', s', i, hVectorSupportBound, hi, rfl⟩ :=
    exists_adapted_basis_containing_vector bot_le ha hs
  have hUniformUpperOrConvexity := hG.up_filtration_properties h j.le_succ
  have hChosenEvenBasisUniform := eval_even_basis_uniform g' i
  have hfix := hUniformUpperOrConvexity.1.eqv.idempotent_fixes_image hChosenEvenBasisUniform
  refine (hAllSublatticeElementsSplit _ (standard_block_support_iff.2 (hfix.fixed_off_of_depends_on (eval_vector_dependsOn_coordinate_image evenIndexEmbedding hs)))).2 ?_
  have htop : conePairing (PrimePowerFiltration.up (j + 1) G (evalEvenResidueVector (basisImage g' i))) (kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))) =
      j * windowLogWidth η := by
    rw [full_range_eq_transformed_basis_sum evenIndexEmbedding hVectorSupportBound.1, cone_pairing_comm,
      (pairing_and_box_convolution_at_mem (basis_coordinates_independent g' (range d))
        (fun i' _ ↦ ⟨partitionFiltration_is_equivariant_family.replication_bound _ (eval_even_basis_uniform g' i'), partitionFiltration_is_equivariant_family.eqv.idempotent_fixes_image (eval_even_basis_uniform g' i')⟩)
        (mem_range.2 hi) (IsFixedNonnegativePair.symm (fixed_nonnegative_pair_with_full hChosenEvenBasisUniform ⟨hUniformUpperOrConvexity.1.replication_bound _ hChosenEvenBasisUniform, hfix⟩))).1]
    exact hUniformUpperOrConvexity.2.2.2.2.1 _ hChosenEvenBasisUniform
  have statusFlagWeight : conePairing (fullRangeFiltrationLift G d) (PrimePowerFiltration.up (j + 1) G (evalEvenResidueVector (basisImage g' i))) = j * windowLogWidth η :=
    submodule_lift_pairing_up_vector h hG le_rfl ha hs
  rw [htop, cone_pairing_comm _ (fullRangeFiltrationLift G d), statusFlagWeight]
  linarith [pairing_invariant_nonneg_of_self_le hUniformUpperOrConvexity.1 hUniformUpperOrConvexity.2.1 hChosenEvenBasisUniform (⟨_, hTailSumFixed⟩ : IsFixedOverFiniteDigits _)]
/-- A successor term convolved with its coordinate complement can be written using the full lift and an adjustment fixed by the coordinate range. -/
theorem exists_local_adjustment_to_full_lift {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) c ∧
      prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W =
        (fullRangeFiltrationLift G d ⊞₂ c) ⊞₂ digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) := by
  have hfi := fun i' ↦ successor_tail_is_fixed_pair h hG (eval_even_basis_uniform g i')
  have hCoordinateCompatibility : ∀ i' ∈ range d, ∀ x : W.M.F, IsFixedOverVariable (evalEvenResidueVector (basisImage g i')) x →
      IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) x := fun i' hi' x hx ↦
    hx.mono (determined_by_restrict_of_depends_on (eval_vector_dependsOn_coordinate_image evenIndexEmbedding (hg.2 i' (mem_range.1 hi'))))
  let u := fun i' ↦ if i' = i then prependDigitFiltration G (evalEvenResidueVector (basisImage g i')) else kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i'))
  let c' := fun i' ↦ if i' = i then 0 else tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i'))
  refine ⟨finsetBoxFold (range d) c', IsBoxCone.finsetBoxFold (fixed_over_variable_is_closed_cone _).1 fun i' hi' ↦ ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(fixed_over_variable_is_closed_cone _).1.zero, hCoordinateCompatibility i' hi' _ (tail_complement_nonnegative_fixed h hG (eval_even_basis_uniform g i')).2]
  obtain ⟨K, hK, hFiniteFamilyBound, -⟩ := exists_flat_cone_of_indep_family (basis_coordinates_independent g (range d)) (x := fun a ↦ u a) fun a ↦ by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).replication_bound, (hfi a).fix⟩,
      ⟨partitionFiltration_is_equivariant_family.replication_bound _ (eval_even_basis_uniform g a), partitionFiltration_is_equivariant_family.eqv.idempotent_fixes_image (eval_even_basis_uniform g a)⟩]
  have hErasedSumComparison := finset_box_fold_insert_of_mem_cone hK (notMem_erase i (range d)) (u := u) fun i' hi' ↦
    hFiniteFamilyBound ⟨i', insert_erase (mem_range.2 hi) ▸ hi'⟩
  rw [insert_erase (mem_range.2 hi)] at hErasedSumComparison
  have hL : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)
      (finsetBoxFold ((range d).erase i) fun i' ↦ kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i'))) :=
    IsFixedOverVariable.fixed_off_of_depends_on (IsBoxCone.finsetBoxFold (fixed_over_variable_is_closed_cone _).1 fun i' hi' ↦ hCoordinateCompatibility i' (mem_of_mem_erase hi') _
      (partitionFiltration_is_equivariant_family.eqv.idempotent_fixes_image (eval_even_basis_uniform g i'))) (depends_on_restrict_digit_coordinates _)
  rw [coordinate_complement_eq_erase_box_neg hg hi,
    box_assoc_coordinate_complement (IsFixedOverVariable.fixed_off_of_depends_on (hCoordinateCompatibility i (mem_range.2 hi) _ (hfi i).fix) (depends_on_restrict_digit_coordinates _)) hL,
    full_range_lift_eq_successor_basis_sum h hG hg,
    (indep_convolution_pairing_and_box (Z := fun i' ↦ evalEvenResidueVector (basisImage g i')) (basis_coordinates_independent g (range d)) fun i' _ ↦ ?_).2.2]
  · congr 1
    rw [show (finsetBoxFold ((range d).erase i) fun i' ↦ kernelPartitionFiltration W (evalEvenResidueVector (basisImage g i'))) =
        finsetBoxFold ((range d).erase i) u from
      finset_box_fold_congr_on fun i' hi' ↦ by simp [u, ne_of_mem_erase hi'],
      ← show u i = prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) by simp [u], ← hErasedSumComparison]
    exact finset_box_fold_congr_on fun i' _ ↦ by by_cases e : i' = i <;>
      simp [u, c', e, cone_box_comm _ (0 : W.M.F), box_zero_left,
        hG.prepend_box_tail_complement_eq_full h (eval_even_basis_uniform g i')]
  · dsimp only [c']; split_ifs
    exacts [fixed_nonnegative_pair_zero (hfi i').replication_bound (hfi i').fix, successor_tail_is_fixed_pair h hG (eval_even_basis_uniform g i')]
/-- The tail complement and shifted successor are opposite, and both eventually pair to zero with every supported submodule lift. -/
theorem tail_complement_opposite_and_orthogonal (g : PrimePowerFinitaryAut p j) (i : ℕ) :
    ValuedFiltration.IsOppositeFiltration (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) (prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) ∧
    ∀ᶠ d in atTop, ∀ IndicatorTermIndex ≤ residueCoordinateRange p d, conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) = 0 ∧
      conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) = 0 := by
  have hCompatibleFiltrationPair := successor_tail_is_fixed_pair h hG (eval_even_basis_uniform g i)
  have hInducedComparison := (complementPair ⟨hCompatibleFiltrationPair.second_nonnegative, hCompatibleFiltrationPair.fix'.on (even_basis_block_is_coordinate g i).ge⟩ ⟨hCompatibleFiltrationPair.replication_bound, hCompatibleFiltrationPair.fix.on (even_basis_block_is_coordinate g i).ge⟩
      (by rw [cone_box_comm, hG.prepend_box_tail_complement_eq_full h (eval_even_basis_uniform g i), (even_basis_block_is_coordinate g i).top])).1
  refine ⟨hInducedComparison, ?_⟩
  filter_upwards [finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g, eventually_gt_atTop i] with d hg hi IndicatorTermIndex hB
  have hz := submodule_lift_nonnegative_fixed_pairing h hG hB
  have hnn : ∀ i' ∈ range d, 0 ≤ conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i'))) :=
    fun i' _ ↦ hz.2.2 _ ((tail_complement_nonnegative_fixed h hG (eval_even_basis_uniform g i')).2.fixed_over_finite_digits_of_local (even_basis_block_is_coordinate g i').localExpansion)
  have hsum := pairing_finset_box_fold (submoduleFiltrationLift G IndicatorTermIndex d) (range d) fun i' ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i'))
  have h2 := MetricCone.pairing_sum_le_pairing_box (submoduleFiltrationLift G IndicatorTermIndex d) (fullRangeFiltrationLift G d)
    (finsetBoxFold (range d) fun i' ↦ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i')))
  rw [full_range_lift_box_tails_eq_full h hG hg, submodule_lift_pairing_full_eq_extension h hG hB] at h2
  have ha := (sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := MetricCone.pairing_sum_le_pairing_box (submoduleFiltrationLift G IndicatorTermIndex d) (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i)))
      (prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from hInducedComparison, cone_pairing_zero_right] at h3; linarith
  · obtain ⟨c, hc, e⟩ := exists_local_adjustment_to_full_lift h hG hg hi
    have hVc : IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) (fullRangeFiltrationLift G d ⊞₂ c) :=
      (fixed_over_variable_is_closed_cone _).1.box _ (submodule_lift_nonnegative_fixed_pairing h hG le_rfl).2.1 _ hc
    have hp := supported_compatible_with_block_inverse (W := W) (submodule_lift_supported_even_range h hG hB); unfold MetricCone.FlatLocus at hp
    rw [e, FlatLocus.pairing_sum_le_pairing_box (partition_and_support_complement_opposite _).symm (supported_compatible_with_block_inverse (hVc.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)))
      (supported_compatible_with_block_inverse (submodule_lift_supported_even_range h hG hB))]
    linarith [MetricCone.pairing_sum_le_pairing_box (submoduleFiltrationLift G IndicatorTermIndex d) (fullRangeFiltrationLift G d) c, hz.2.2 c ⟨_, hc⟩, submodule_lift_pairing_full_eq_extension h hG hB]
variable {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ)
include hφ
theorem dual_kernel_eq_truncation_of_support (hd : ∀ i, d ≤ i → φ (single i 1) = 0) :
    dualKernelFiltration D η l G φ = truncatedDualKernelFiltration D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hVectorSupportBound⟩ := exists_sparse_basis_for_dual_kernel (j := j) hφ
  have key (e) (he : ∀ i, e ≤ i → φ (single i 1) = 0) := truncated_dual_kernel_eq_sparse_model h hG hi hsupp hoff hVectorSupportBound (d := e)
    fun m hm ↦ mem_range.2 (lt_of_not_ge fun hle ↦ (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (single i 1) = 0 := ⟨d, hd⟩
  rw [dualKernelFiltration, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]
/-- The dual kernel filtration is nonnegative and supported on the even coordinates corresponding to any finite support of the functional. -/
theorem dual_kernel_nonnegative_and_supported : IsNonpositiveOnFixedPoints (dualKernelFiltration D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (single i 1) = 0) →
    IsFixedOffCoordinates (s.image fun i => digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)) (dualKernelFiltration D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hVectorSupportBound⟩ := exists_sparse_basis_for_dual_kernel (j := j) hφ
  have htd : t ⊆ range d :=
    fun m hm ↦ mem_range.2 (lt_of_not_ge fun hle ↦ (ht m).1 hm (hd m hle))
  rw [dual_kernel_eq_truncation_of_support h hG hφ hd]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have statusFlagWeight := full_extension_opposite_properties h hG (identity_aut_supported_in_range d)
    have hK : LinearMap.ker φ ⊓ residueCoordinateRange p d ≤ residueCoordinateRange p d := inf_le_right
    have := (replication_bound_box_either_opposite statusFlagWeight.1 ⟨(submodule_lift_nonnegative_fixed_pairing h hG le_rfl).1, _, submodule_lift_supported_even_range h hG le_rfl⟩
      ⟨statusFlagWeight.2.1, _, statusFlagWeight.2.2.1⟩ (submodule_lift_nonnegative_fixed_pairing h hG hK).1 (statusFlagWeight.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨hConditionalSumFixed, hTailSumFixed⟩ := sparse_kernel_sums_fixed_by_support h hG hi hsupp
    have hc := (fixed_off_is_closed_cone (X := W.M.F) (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding t)).1
    rw [truncated_dual_kernel_eq_sparse_model h hG hi hsupp hoff hVectorSupportBound htd]
    exact (hc.box _ (hc.box _ (hConditionalSumFixed.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)) _ (hTailSumFixed.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _))) _
      (SpecialFiberModel.digit_complement_supported _)).mono
      (image_subset_image fun m hm ↦ not_not.1 fun hms ↦ (ht m).1 hm (hs m hms))
theorem eventually_base_pairing_dual_kernel_zero : ∀ᶠ d in atTop, conePairing (baseFiltrationAtDepth G d) (dualKernelFiltration D η l G φ) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop N] with d hd
  rw [dual_kernel_eq_truncation_of_support h hG hφ fun i hi ↦ hN i (hd.trans hi)]
  have statusFlagWeight := full_extension_opposite_properties h hG (identity_aut_supported_in_range d)
  have hBaseCompatibleWithFullExtension : ValuedFiltration.IsSplitAlongFiltration (fullRangeFiltrationLift G d) (fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) d) (baseFiltrationAtDepth G d) := by
    rw [← submodule_lift_bot_eq_base h hG]; exact statusFlagWeight.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := statusFlagWeight.1.is_split_along_iff_flat_locus.1 hBaseCompatibleWithFullExtension
  unfold MetricCone.FlatLocus at hp
  rw [truncatedDualKernelFiltration, statusFlagWeight.1.symm.pairing_sum_le_pairing_box (statusFlagWeight.2.2.2.1 _ d inf_le_right le_rfl).symm hBaseCompatibleWithFullExtension.symm, ← hp, fullRangeFiltrationLift, ← submodule_lift_bot_eq_base h hG,
    (submodule_lift_pairing_and_modularity h hG bot_le inf_le_right).1, (submodule_lift_pairing_and_modularity h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]
omit hφ in
theorem dual_kernel_coordinate_eq_box (i : ℕ) : dualKernelFiltration D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evalEvenResidueVector (residueBasisVector i)) ⊞₂ (tailComplementFiltration D η l j (evalEvenResidueVector (residueBasisVector i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W) := by
  have hf : IsFiniteNonzeroCovector p (Finsupp.lapply i : DigitCovector p) :=
    ⟨fun e ↦ by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn ↦ by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, hVectorSupportBound⟩ := exists_sparse_basis_for_dual_kernel (j := j) hf
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [dual_kernel_eq_truncation_of_support h hG hf (d := i + 1) fun n hn ↦ by simp [show n ≠ i by omega],
    truncated_dual_kernel_eq_sparse_model h hG hi' hsupp hoff hVectorSupportBound
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : IsLocallyUniform (evalEvenResidueVector (residueBasisVector i : PrimePowerCoordinateModule p j)) := by simpa [basisImage] using eval_even_basis_uniform (1 : PrimePowerFinitaryAut p j) i
  have hRenamedCoordinateSupport : DependsOn (evalEvenResidueVector (residueBasisVector i : PrimePowerCoordinateModule p j)) (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding {i} : Set RichIndex) :=
    eval_vector_dependsOn_coordinate_image evenIndexEmbedding Finsupp.support_single_subset
  rw [show (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W = digitSupportComplement W (embeddedCoordinateSet (p ^ (j + 1)) evenIndexEmbedding {i}) by
      rw [DigitBlock.negateInput, transformedCoordinateBlock, map_one, one_smul, embeddedCoordinateSet, Finset.image_singleton],
    box_assoc_coordinate_complement ((hG.up_filtration_properties h j.le_succ).1.eqv.idempotent_fixes_image hU |>.fixed_off_of_depends_on hRenamedCoordinateSupport)
      ((tail_complement_nonnegative_fixed h hG hU).2.fixed_off_of_depends_on hRenamedCoordinateSupport),
    sparseKernelFiltration, finset_box_fold_singleton, finset_box_fold_singleton, conditional_successor_of_false G (not_not.2 rfl), hfr]
  rfl
end Shukta.DigitFiltrations
end
end
end

section
@[expose] public section
open Finset Finsupp

open Filter

open scoped NNReal

noncomputable section

namespace Shukta.DigitFiltrations

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

/-- A successor realization packages the relative ultralimit and a projective system realizing residue lines and dual kernels. -/
structure SuccessorFiltrationRealization (D : SingleDigitFiltrationSystem W) (η l : ℝ) (G : PrimePowerFiltration W j) where
  T : EquivariantRelativeUltralimit (evenBasisAction W j) (baseFiltrationAtDepth G)
  Z : DigitFiltrationModel p T.N
  line_realization_eq_submodule_limit : ∀ d : DigitVector p, d ≠ 0 → Z.F 1 d = T.low (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}))
  dual_realization_eq_embedded_kernel : ∀ φ, IsFiniteNonzeroCovector p φ → Z.H 1 φ = T.gradedTarget.actOnFiltration2 (dualKernelFiltration D η l G φ)

namespace SuccessorFiltrationRealization

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j} (O : SuccessorFiltrationRealization D η l G)

abbrev gradedTarget (u : W.M.F) : O.T.N.F := O.T.gradedTarget.actOnFiltration2 u

abbrev G' (a : PrimePowerCoordinateModule p j) : O.T.N.F := O.gradedTarget (G.up (j + 1) (evalEvenResidueVector a))

/-- Takes the relative ultralimit of the lifted basis sums with one specified coordinate removed. -/
def erasedBasisLimit (g : PrimePowerFinitaryAut p j) (i : ℕ) : O.T.N.F := O.T.low fun d => basisFiltrationSum G g ((Finset.range d).erase i)

end SuccessorFiltrationRealization

namespace SuccessorBasisFiltrations
open DigitFrameOperations
theorem two_le_succ_prime_power : 2 ≤ p ^ (j + 1) := DigitFrameOperations.two_le_residue_prime p j
theorem reduce_residue_basis_vector (l : ℕ) : reduceFinsuppModPrime (residueBasisVector l : PrimePowerCoordinateModule p j) = Finsupp.single l 1 :=
  DigitFrameOperations.reduce_residue_basis_vector l
theorem reduce_residue_vector_add (a b : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (a + b) = reduceFinsuppModPrime a + reduceFinsuppModPrime b :=
  DigitFrameOperations.reduce_residue_vector_add a b
theorem reduce_residue_vector_smul (c : ZMod (p ^ (j + 1))) (a : PrimePowerCoordinateModule p j) : reduceFinsuppModPrime (c • a) = zmodBaseDigit p 0 c • reduceFinsuppModPrime a :=
  DigitFrameOperations.reduce_residue_vector_smul c a
theorem exists_residue_vector_lift (d : DigitVector p) : ∃ a : PrimePowerCoordinateModule p j, reduceFinsuppModPrime a = d :=
  reduce_residue_vector_surjective d
/-- Every finitary prime power automorphism induces a finitary automorphism after reduction modulo p. -/
theorem exists_reduced_basis_aut (g : PrimePowerFinitaryAut p j) : ∃ c : finitaryDigitAutomorphisms p, ∀ a, c.1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a) :=
  ⟨⟨(DigitFrameOperations.inducedValuation g).1, (DigitFrameOperations.inducedValuation g).2⟩, reduce_aut_apply_vector g⟩
omit [Fact p.Prime] in
theorem identity_basis_image (l : ℕ) : basisImage (1 : PrimePowerFinitaryAut p j) l = residueBasisVector l := rfl
theorem reduced_basis_image_ne_zero (g : PrimePowerFinitaryAut p j) (i : ℕ) : reduceFinsuppModPrime (basisImage g i) ≠ 0 :=
  DigitFrameOperations.reduced_basis_image_ne_zero g i
theorem linear_independent_distinct_basis_pair {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(single i 1 : DigitVector p), single i' 1] :=
  LinearIndependent.pair_iff.2 fun s t hst ↦ by simpa [h, h.symm] using And.intro (Finsupp.ext_iff.1 hst i) (Finsupp.ext_iff.1 hst i')
/-- A vector whose reduction lies outside the initial coordinate span can be inserted into a basis fixing all earlier standard vectors. -/
theorem exists_aut_basis_eq_fixing_prefix {i : ℕ} {a : PrimePowerCoordinateModule p j} (ha : ¬ HasInitialDigitSupport p i (reduceFinsuppModPrime a)) :
    ∃ g : PrimePowerFinitaryAut p j, basisImage g i = a ∧ ∀ l < i, basisImage g l = residueBasisVector l := by
  let v : Fin (i + 1) → PrimePowerCoordinateModule p j := Fin.snoc (fun k : Fin i ↦ residueBasisVector k) a
  have statusFlagWeight : (fun k ↦ reduceFinsuppModPrime (v k)) =
      Fin.snoc (fun k : Fin i ↦ (single (k : ℕ) 1 : DigitVector p)) (reduceFinsuppModPrime a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k ↦ by simp [v, reduce_residue_basis_vector]) k
  have indep : LinearIndependent (ZMod p) fun k ↦ reduceFinsuppModPrime (v k) := by
    rw [statusFlagWeight, linearIndependent_finSnoc]
    exact ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i ↦ (k : ℕ)) Fin.val_injective,
      fun mem ↦ ha (coe_subset.1 ((mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k ↦
          single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame v indep Fin.valEmbedding
  refine ⟨g, by simpa [v] using hg (Fin.last i), fun l hl ↦ ?_⟩
  have := hg (Fin.castSucc ⟨l, hl⟩)
  simp only [v, Fin.snoc_castSucc] at this
  exact this
/-- A residue vector with nonzero reduction is the first basis vector of some finitary automorphism. -/
theorem exists_aut_first_basis_eq_of_reduce_ne {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) : ∃ g : PrimePowerFinitaryAut p j, basisImage g 0 = a :=
  (exists_aut_basis_eq_fixing_prefix (i := 0) (a := a) (by simpa [HasInitialDigitSupport, subset_empty] using ha)).imp fun _ ↦ And.left
theorem eventually_finsupp_support_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ range n :=
  eventually_atTop.2 ((exists_nat_subset_range _).imp fun _ h _ hm ↦ h.trans (range_mono hm))
theorem eventually_span_single_le_residue_range (d : DigitVector p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ residueCoordinateRange p n :=
  (eventually_finsupp_support_subset_range d).mono fun _ h ↦ (Submodule.span_singleton_le_iff_mem _ _).2 ((mem_supported _ _).2 (coe_subset.2 h))
theorem coordinate_functional_admissible (i : ℕ) : IsFiniteNonzeroCovector p (Finsupp.lapply i) :=
  ⟨fun h ↦ by simpa using LinearMap.congr_fun h (single i 1), eventually_atTop.2 ⟨i + 1, fun n hn ↦ by simp [e, single_apply]; omega⟩⟩
theorem exists_dual_eval_eq_one {d : DigitVector p} (hd : d ≠ 0) : ∃ φ : DigitCovector p, IsFiniteNonzeroCovector p φ ∧ φ d ≠ 0 :=
  let ⟨l, hl⟩ := ne_iff.1 hd; ⟨_, coordinate_functional_admissible l, by simpa using hl⟩
theorem dual_fixed_by_supported_reduced_aut {g : PrimePowerFinitaryAut p j} {i : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g i) {c : finitaryDigitAutomorphisms p}
    (hc : ∀ a, c.1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a))
    {φ : DigitCovector p} (hφ : AnnihilatesInitialDigits p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := lhom_ext fun l b ↦ by
    show φ (c.1 (single l b)) = φ (single l b)
    rw [← smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (single l 1) = reduceFinsuppModPrime (g.1 (residueBasisVector l)) by rw [← hc, reduce_residue_basis_vector]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl, ← Finsupp.sum_single (reduceFinsuppModPrime _), Finsupp.sum, map_sum]
      exact sum_eq_zero fun k hk ↦ by
        rw [← smul_single_one, map_smul, hφ k (mem_range.1 (support_mapRange.trans (hg.2 l hl) hk)), _root_.smul_zero]
    · rw [show (residueBasisVector l : PrimePowerCoordinateModule p j) = single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (reduce_residue_basis_vector l)
  exact LinearMap.ext fun v ↦ by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
/-- Returns the standard prime power basis combination representing a projective line direction. -/
def primePowerProjectiveLineVector (j : ℕ) : OnePoint (ZMod p) → PrimePowerCoordinateModule p j
  | OnePoint.infty => residueBasisVector 1
  | (s : ZMod p) => residueBasisVector 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • residueBasisVector 1
/-- Returns the standard basis vector complementary to the projective line direction. -/
def projectiveComplementVector (j : ℕ) : OnePoint (ZMod p) → PrimePowerCoordinateModule p j
  | OnePoint.infty => residueBasisVector 0
  | (_ : ZMod p) => residueBasisVector 1
omit [Fact p.Prime] in
theorem eval_projective_line_vector (v : OnePoint (ZMod p)) : evalEvenResidueVector (primePowerProjectiveLineVector j v) = projectiveLinearDigit (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show constraintProjection _ evenIndexEmbedding (residueBasisVector 0 + _ • residueBasisVector 1) = _
    rw [hom_eval_add, digit_linear_form_smul]
    rfl
omit [Fact p.Prime] in
theorem eval_projective_complement_vector (v : OnePoint (ZMod p)) :
    evalEvenResidueVector (projectiveComplementVector j v) = projectiveComplementDigit (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector 1)) v := by
  induction v using OnePoint.rec <;> rfl
theorem reduce_projective_line_vector (v : OnePoint (ZMod p)) :
    reduceFinsuppModPrime (primePowerProjectiveLineVector j v) = projectiveLineVector p (single 0 1) (single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact reduce_residue_basis_vector 1
  | coe s =>
    show reduceFinsuppModPrime (residueBasisVector 0 + _ • residueBasisVector 1) = single 0 1 + s • single 1 1
    rw [reduce_residue_vector_add, reduce_residue_vector_smul, reduce_residue_basis_vector, reduce_residue_basis_vector, zero_digit_nat_lift_eq]
/-- A finitary automorphism realizes the projective line and its complement as its first two vectors and preserves their span. -/
theorem exists_aut_projective_basis (v : OnePoint (ZMod p)) :
    ∃ g : PrimePowerFinitaryAut p j, basisImage g 0 = primePowerProjectiveLineVector j v ∧ basisImage g 1 = projectiveComplementVector j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (basisImage (1 : PrimePowerFinitaryAut p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k ↦ reduceFinsuppModPrime (![primePowerProjectiveLineVector j v, projectiveComplementVector j v] k) := by
    rw [show (fun k ↦ reduceFinsuppModPrime (![primePowerProjectiveLineVector j v, projectiveComplementVector j v] k)) = ![reduceFinsuppModPrime (primePowerProjectiveLineVector j v), reduceFinsuppModPrime (projectiveComplementVector j v)]
      from funext fun k ↦ by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [primePowerProjectiveLineVector, projectiveComplementVector, reduce_residue_basis_vector] using linear_independent_distinct_basis_pair (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, reduce_projective_line_vector (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [projectiveLineVector, projectiveComplementVector, reduce_residue_basis_vector] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame _ indep Fin.valEmbedding
  have g0 : basisImage g 0 = primePowerProjectiveLineVector j v := hg 0
  have g1 : basisImage g 1 = projectiveComplementVector j v := hg 1
  refine ⟨g, g0, g1, ?_⟩
  simp only [coe_insert, coe_singleton, Set.image_insert_eq, Set.image_singleton, g0, g1, identity_basis_image]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {residueBasisVector 0 + _ • residueBasisVector 1, residueBasisVector 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩

theorem inverse_basis_rename_eval_eq_coordinate (g : PrimePowerFinitaryAut p j) (i : ℕ) :
    renameDigits (asymptoticSlope _ evenIndexEmbedding g)⁻¹ (evalEvenResidueVector (basisImage g i)) = tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding i) := by
  have h := DigitProbabilityLemmas.rename_digits_mul_inv_cancel (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g)⁻¹ (evalEvenResidueVector (residueBasisVector i : PrimePowerCoordinateModule p j))
  rw [inv_inv, finitary_rename_digit_linear_form evenIndexEmbedding two_le_succ_prime_power] at h
  exact h.trans (digit_linear_form_single_one evenIndexEmbedding i)

theorem even_basis_eval_uniform (g : PrimePowerFinitaryAut p j) (i : ℕ) : IsLocallyUniform (evalEvenResidueVector (basisImage g i)) := eval_even_basis_uniform g i

theorem basis_coord_fixed_implies_on_block {g : PrimePowerFinitaryAut p j} {i : ℕ} {y : W.M.F} (hy : IsFixedOverVariable (evalEvenResidueVector (basisImage g i)) y) :
    (transformedCoordinateBlock evenIndexEmbedding g i).IsFinitelySupportedSubspace y := by
  have h := hy.smul (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g)⁻¹
  rw [inverse_basis_rename_eval_eq_coordinate] at h
  exact h.fixed_off_of_depends_on (I := {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i)}) fun x y e ↦ by
    simp only [tensorFunctional]; rw [e _ (by simp)]

theorem mem_even_coordinate_image_iff {q i : ℕ} {s : Finset ℕ} :
    digitCoordinate q (evenIndexEmbedding i) ∈ s.image (fun l => digitCoordinate q (evenIndexEmbedding l)) ↔ i ∈ s := by
  simp only [mem_image]
  refine ⟨fun ⟨l, hl, e⟩ ↦ ?_, fun h ↦ ⟨i, h, rfl⟩⟩
  rwa [← evenIndexEmbedding.injective (congrArg Prod.snd e : evenIndexEmbedding l = evenIndexEmbedding i)]

theorem mem_coordinate_range_iff {q n i : ℕ} : digitCoordinate q (evenIndexEmbedding i) ∈ prefixDigitCoordinates q evenIndexEmbedding n ↔ i < n := by
  rw [prefixDigitCoordinates, mem_even_coordinate_image_iff, mem_range]

theorem block_supported_in_basis_range {g : PrimePowerFinitaryAut p j} {i n : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) (hi : i < n) {y : W.M.F}
    (hy : (transformedCoordinateBlock evenIndexEmbedding g i).IsFinitelySupportedSubspace y) : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding n) y := by
  simpa only [transformedCoordinateBlock, smul_inv_smul] using (IsFixedOffCoordinates.mono hy (singleton_subset_iff.2 (mem_coordinate_range_iff.2 hi))).renaming
    (finitary_renaming_on_prefix_support evenIndexEmbedding two_le_succ_prime_power hg)

theorem depends_on_restrict_digit_coordinates (I : Finset RichIndex) : DependsOn (restrictDigitCoordinates I) (I : Set RichIndex) :=
  DigitProbabilityLemmas.depends_on_restrict_digit_coordinates I

variable [W.IsDense]

private theorem coordinates_eq_of_eval_eq {q l : ℕ} (hq : 2 ≤ q) {ω ω' : DigitSampleSpace} (h : tensorFunctional q l ω = tensorFunctional q l ω') :
    ω (digitCoordinate q l) = ω' (digitCoordinate q l) := by
  have hs : AlphabetFamily.size (digitCoordinate q l) = q := by simp [digitCoordinate, AlphabetFamily.size]; omega
  have := congrArg ZMod.val h
  simp only [tensorFunctional] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem other_basis_family_outside_block {g : PrimePowerFinitaryAut p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : IsFixedOverVariable (fun ω α => evalEvenResidueVector (basisImage g (ι α)) ω) y) : (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W y := by
  classical
  refine ((hy.smul (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g)⁻¹).fixed_off_of_depends_on
    (I := univ.image fun α ↦ digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding (ι α)))
    fun x x' e ↦ funext fun α ↦ ?_).complCoordPartition
    (disjoint_singleton_left.2 ?_)
  · show renameDigits _ (evalEvenResidueVector (basisImage g (ι α))) x = renameDigits _ (evalEvenResidueVector (basisImage g (ι α))) x'
    rw [inverse_basis_rename_eval_eq_coordinate]; simp only [tensorFunctional]; rw [e _ (by simp)]
  · simp only [mem_image, not_exists, not_and]
    exact fun α _ e ↦ hι α (evenIndexEmbedding.injective (congrArg Prod.snd e))

theorem prefix_fixed_outside_later_basis_block {g : PrimePowerFinitaryAut p j} {i : ℕ} (hg : ∀ l < i, basisImage g l = residueBasisVector l) {y : W.M.F}
    (hy : IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding i)) y) : (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W y := by
  refine other_basis_family_outside_block (σ := Fin i) Fin.val (fun α ↦ α.2.ne)
    (hy.mono fun x x' e ↦ funext fun ⟨n, hn⟩ ↦ ?_)
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
  have hl := mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, digit_linear_form_single_one evenIndexEmbedding l] at this
  exact coordinates_eq_of_eval_eq two_le_succ_prime_power this

theorem disjoint_support_outside_basis_block {g : PrimePowerFinitaryAut p j} {i n : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) (hi : i < n) {I : Finset RichIndex}
    (hI : Disjoint (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding n) I) {y : W.M.F} (hy : IsFixedOffCoordinates I y) :
    (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W y := by
  show IsGeneratedAwayFiltration W {digitCoordinate _ _} ((asymptoticSlope _ evenIndexEmbedding g)⁻¹ • y)
  rw [hy _ _ (finitary_renaming_on_prefix_support evenIndexEmbedding two_le_succ_prime_power hg).renaming_inv hI.symm]
  exact hy.complCoordPartition (disjoint_singleton_left.2 (disjoint_left.1 hI (mem_coordinate_range_iff.2 hi)))

theorem block_box_outside_pairing {B : DigitBlock} {x y u : W.M.F} (hN : IsNonpositiveOnFixedPoints x) (hx : B.IsFinitelySupportedSubspace x) (hy : B.IsOffDivisor W y)
    (hu : B.IsOffDivisor W u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  have hK : IsBoxCone (Set.range fun c : ℝ≥0 ↦ c • x) := ⟨⟨0, MetricCone.zero_smul_cone_point x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩⟩
  have := (box_product_identities_of_cone hK (fun z ⟨c, e⟩ ↦ e ▸ ⟨fun q hq ↦ by
      rw [cone_pairing_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (block_fixed_set_is_closed_cone B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, MetricCone.zero_smul_cone_point x⟩ hy hu).2.1
  rwa [box_zero_left, cone_pairing_zero_right, zero_add] at this

theorem basis_convolution_erase (g : PrimePowerFinitaryAut p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, IsNonpositiveOnFixedPoints (x l) ∧ IsFixedOverVariable (evalEvenResidueVector (basisImage g l)) (x l)) : finsetBoxFold s x = x i ⊞₂ finsetBoxFold (s.erase i) x := by
  classical
  obtain ⟨𝒦, hCone, hK, -⟩ := exists_flat_cone_of_indep_family (σ := s) (Z := fun α ↦ evalEvenResidueVector (basisImage g α))
    (locally_uniform_pi_iff.1 (even_basis_family_uniform g (Function.Embedding.subtype _))).2 (x := fun α ↦ x α) fun α ↦ hx α
  conv_lhs => rw [← insert_erase hi]
  exact finset_box_fold_insert_of_mem_cone hCone (by simp) fun l hl ↦ hK ⟨l, by rwa [insert_erase hi] at hl⟩

omit [W.IsDense] in
theorem finset_box_fold_congr_on {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    finsetBoxFold s x = finsetBoxFold s y := DigitFrameOperations.finset_box_fold_congr_on e

/-- A functional vanishing on a coordinate prefix yields a kernel filtration supported on a finite block disjoint from that prefix. -/
theorem exists_dual_kernel_support_off_prefix {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
    {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) {n : ℕ} (hn : AnnihilatesInitialDigits p n φ) :
    ∃ I, Disjoint (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding n) I ∧ IsFixedOffCoordinates I (dualKernelFiltration D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := exists_sparse_basis_for_dual_kernel (j := j) hφ
  refine ⟨t.image fun i ↦ digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i), disjoint_left.2 fun x hx hx' ↦ ?_,
    (dual_kernel_nonnegative_and_supported h hG hφ).2 t fun m hm ↦ not_not.1 fun hSideCondition ↦ hm ((ht m).2 hSideCondition)⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
  exact (ht a).1 (mem_even_coordinate_image_iff.1 hx') (hn a (mem_range.1 ha))

variable {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)

include h hG

theorem lifted_filtration_regular : IsEquivariantReplicationFamily (G.up (j + 1)) := (IsDiscriminantCoprimePrime.up_filtration_properties h hG (Nat.le_succ j)).1

theorem up_even_eval_nonnegative_fixed {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    IsNonpositiveOnFixedPoints (G.up (j + 1) (evalEvenResidueVector a)) ∧ IsFixedOverVariable (evalEvenResidueVector a) (G.up (j + 1) (evalEvenResidueVector a)) :=
  ⟨(lifted_filtration_regular h hG).replication_bound _ (eval_even_vector_uniform_of_reduction_ne ha),
    fun g hg ↦ ((lifted_filtration_regular h hG).eqv g _ (eval_even_vector_uniform_of_reduction_ne ha)).trans (by rw [hg])⟩

theorem prepend_even_eval_nonnegative_fixed {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) : IsNonpositiveOnFixedPoints (prependDigitFiltration G (evalEvenResidueVector a)) ∧ IsFixedOverVariable (evalEvenResidueVector a) (prependDigitFiltration G (evalEvenResidueVector a)) :=
  have d := successor_tail_is_fixed_pair h hG (eval_even_vector_uniform_of_reduction_ne ha); ⟨d.replication_bound, d.fix⟩

theorem tail_complement_eval_nonnegative_fixed {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    IsNonpositiveOnFixedPoints (tailComplementFiltration D η l j (evalEvenResidueVector a)) ∧ IsFixedOverVariable (evalEvenResidueVector a) (tailComplementFiltration D η l j (evalEvenResidueVector a)) :=
  tail_complement_nonnegative_fixed h hG (eval_even_vector_uniform_of_reduction_ne ha)

theorem lifted_digit_norm_sq {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) : radialNorm (G.up (j + 1) (evalEvenResidueVector a)) ^ 2 = j * windowLogWidth η :=
  IsDiscriminantCoprimePrime.radial_norm_sq_eq_weighted_rank_sum h hG ((eval_even_vector_uniform_of_reduction_ne ha).comp (equal_fiber_sizes_truncate (Nat.le_succ j)))

theorem erased_basis_sum_outside_block (g : PrimePowerFinitaryAut p j) (i : ℕ) (s : Finset ℕ) : (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W (basisFiltrationSum G g (s.erase i)) :=
  (DigitBlock.is_closed_cone_away_from_block _).1.finsetBoxFold fun l hl ↦
    other_basis_family_outside_block (σ := Unit) (fun _ ↦ l) (fun _ ↦ ne_of_mem_erase hl) ((up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g l)).2.mono fun _ _ e ↦ congrFun e ())

theorem eventually_base_eq_basis_term_box_erase (g : PrimePowerFinitaryAut p j) (i : ℕ) : ∀ᶠ n in atTop,
    baseFiltrationAtDepth G n = G.up (j + 1) (evalEvenResidueVector (basisImage g i)) ⊞₂ basisFiltrationSum G g ((range n).erase i) := by
  filter_upwards [eventually_base_fixed_and_eq_basis_sum h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, basisFiltrationSum, basisFiltrationSum, basis_convolution_erase g (mem_range.2 hi) fun l ↦ up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g l)]

theorem eventually_line_lift_eq_successor_erase (g : PrimePowerFinitaryAut p j) (i : ℕ) :
    ∀ᶠ n in atTop, submoduleFiltrationLift G (Submodule.span (ZMod p) {reduceFinsuppModPrime (basisImage g i)}) n =
      prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ basisFiltrationSum G g ((range n).erase i) := by
  classical
  filter_upwards [finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := mem_range.2 hi
  rw [submodule_lift_eq_adapted_sum h hG (g := g) (s := {i}) ⟨hn, singleton_subset_iff.2 hi', by simp⟩, selectedSuccessorBasisSum,
    basis_convolution_erase g hi' fun l ↦ by
      split_ifs
      exacts [prepend_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g l), up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g l)], basisFiltrationSum]
  simp only [mem_singleton, ite_true]
  exact congrArg _ (finset_box_fold_congr_on fun l hl ↦ by simp [ne_of_mem_erase hl])

/-- Against filtrations outside the chosen basis block, the line lift and erased basis sum eventually have the same pairing as the base. -/
theorem eventually_line_and_erase_pairing_eq_base {g : PrimePowerFinitaryAut p j} {i : ℕ} {u : W.M.F} (hu : (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W u) : ∀ᶠ n in atTop,
    conePairing (submoduleFiltrationLift G (Submodule.span (ZMod p) {reduceFinsuppModPrime (basisImage g i)}) n) u = conePairing (baseFiltrationAtDepth G n) u ∧
    conePairing (basisFiltrationSum G g ((range n).erase i)) u = conePairing (baseFiltrationAtDepth G n) u := by
  filter_upwards [eventually_base_eq_basis_term_box_erase h hG g i, eventually_line_lift_eq_successor_erase h hG g i] with n hV hz
  have hr := erased_basis_sum_outside_block h hG g i (range n)
  have hG' := up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)
  have hf := prepend_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)
  rw [hz, hV, block_box_outside_pairing hG'.1 (basis_coord_fixed_implies_on_block hG'.2) hr hu, block_box_outside_pairing hf.1 (basis_coord_fixed_implies_on_block hf.2) hr hu]
  exact ⟨rfl, rfl⟩

/-- The local pairing with the lifted coordinate determines the eventual pairing of a bounded equivariant filtration with the full base sequence. -/
theorem eventually_base_pairing_of_local_mass {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) (hle : Le x (kernelPartitionFiltration W))
    (hip : ∀ L, IsLocallyUniform L → conePairing (x L) (G.up (j + 1) L) = j * windowLogWidth η) :
    ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) (x (evalEvenResidueVector a)) = j * windowLogWidth η := by
  obtain ⟨g, rfl⟩ := exists_aut_first_basis_eq_of_reduce_ne ha
  filter_upwards [eventually_matched_single_of_pairing h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip), eventually_base_pairing_signed_model h hG g (single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_base_pairing_successor_vector {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) (prependDigitFiltration G (evalEvenResidueVector a)) = j * windowLogWidth η :=
  eventually_base_pairing_of_local_mass h hG ha (IsDiscriminantCoprimePrime.successor_filtration_regular h hG).eqv (IsDiscriminantCoprimePrime.prepend_digit_le_full h hG) fun _ hL ↦ (IsDiscriminantCoprimePrime.prepend_pairings_and_box_nonnegative h hG hL).1

theorem eventually_base_pairing_full_vector {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) (kernelPartitionFiltration W (evalEvenResidueVector a)) = j * windowLogWidth η :=
  eventually_base_pairing_of_local_mass h hG ha partitionFiltration_equivariant partitionFiltration_le_self (IsDiscriminantCoprimePrime.up_filtration_properties h hG (Nat.le_succ j)).2.2.2.2.1

theorem eventually_base_pairing_lifted_vector {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) (G.up (j + 1) (evalEvenResidueVector a)) = j * windowLogWidth η := by
  filter_upwards [eventually_finsupp_support_subset_range a] with n hn
  rw [← submodule_lift_bot_eq_base h hG (d := n)]
  exact submodule_lift_pairing_up_vector h hG bot_le ha hn

theorem base_pairing_submodule_lift {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)} {n : ℕ} (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) :
    conePairing (baseFiltrationAtDepth G n) (submoduleFiltrationLift G IndicatorTermIndex n) = n * (j * windowLogWidth η) := by
  have := (submodule_lift_pairing_and_modularity h hG (IndicatorTermIndex := ⊥) (otherResidueSubmodule := IndicatorTermIndex) bot_le hB).1
  rwa [submodule_lift_bot_eq_base h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem base_filtration_self_pairing (n : ℕ) : conePairing (baseFiltrationAtDepth G n) (baseFiltrationAtDepth G n) = n * (j * windowLogWidth η) := by
  simpa only [submodule_lift_bot_eq_base h hG] using base_pairing_submodule_lift h hG (n := n) bot_le

theorem line_lift_norm_sq {d : DigitVector p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ residueCoordinateRange p n) :
    radialNorm (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * windowLogWidth η) + Real.log p := by
  have e := (submodule_lift_pairing_and_modularity h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, cone_pairing_self]

theorem line_lift_has_uniform_tails (d : DigitVector p) : IsNonnegSquareIntegrable (baseFiltrationAtDepth G) (submoduleFiltrationLift G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (eventually_span_single_le_residue_range d).exists; submodule_lift_has_uniform_tails h hG hn

end SuccessorBasisFiltrations

end Shukta.DigitFiltrations
open Filter Topology MeasureTheory
open scoped NNReal BigOperators

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}
namespace SuccessorBasisFiltrations
variable {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : SubspaceSystemAction Γ M) (g : Γ)
theorem inner_prod_map_eq (x y : M.F) : conePairing (a.actOnFiltration2 g x) (a.actOnFiltration2 g y) = conePairing x y := isometric_hom_map_innerProd_eq _ _ x y
theorem is_pair_fiber_cone_range_two_maps : IsPairFiberCone {x : M.F × M.F | a.actOnFiltration2 g x.1 = x.2} := by
  refine ⟨map_filtration_zero _ _, fun c x x' (hx : a.actOnFiltration2 g x = x') ↦ hx ▸ map_filtration_smul _ _ c x,
    fun x x' y y' (hx : a.actOnFiltration2 g x = x') (hy : a.actOnFiltration2 g y = y') ↦ hx ▸ hy ▸ map_filtration_convolution _ _ x y,
    isClosed_eq ((isometry_rank_hom_filtration_map _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz ↦ (projective_conv_map_hom p _ _ _ (a.hom g) (a.subspaceRank g Unit)).symm.trans
      (projective_conv_congr_nodes p _ _ _ _ fun v statusFlagWeight ↦ ?_)⟩
  obtain ⟨w, hw, rfl⟩ := mem_map.1 statusFlagWeight
  rw [Function.leftInverse_invFun (primePointEmbedding p).injective]
  exact hz w hw
end SuccessorBasisFiltrations
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
namespace SuccessorBasisFiltrations
theorem compatible_support_pair_of_supported {B : DigitBlock} {x : W.M.F} (hx : B.IsFinitelySupportedSubspace x) : MetricCone.FlatLocus (B.negateInput W) (B.top W) x :=
  ((DigitBlock.opposite_pairs B).is_split_along_iff_flat_locus.mp (DigitBlock.compatible_of_block_supported hx)).symm
omit [W.IsDense] in
theorem coordinate_complement_box_full_eq_zero (B : DigitBlock) : B.negateInput W ⊞₂ B.top W = 0 :=
  (DigitBlock.opposite_pairs (W := W) B).symm
theorem box_of_complement_shifted_pair {B : DigitBlock} {x x' : W.M.F} (hx : B.IsFinitelySupportedSubspace x) (hx' : B.IsFinitelySupportedSubspace x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.negateInput W) ⊞₂ (x ⊞₂ B.negateInput W) = B.negateInput W := by
  have h0 := coordinate_complement_box_full_eq_zero (W := W) B
  have ha := FlatLocus.box h0 (compatible_support_pair_of_supported hx') (compatible_support_pair_of_supported (DigitBlock.finitely_supported_top B).2)
  rw [← FlatLocus.box_assoc_on_compatible_points h0 ha (compatible_support_pair_of_supported hx), cone_box_comm (x' ⊞₂ B.negateInput W) x,
    ← FlatLocus.box_assoc_on_compatible_points h0 (compatible_support_pair_of_supported hx) (compatible_support_pair_of_supported hx'), e, cone_box_comm (B.top W), h0, box_zero_left]
variable (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) (g : PrimePowerFinitaryAut p j) (i : ℕ)
include h hG
theorem reference_line_compatible_span_pair :
    ∀ᶠ n in atTop, ValuedFiltration.IsSplitAlongFiltration ((transformedCoordinateBlock evenIndexEmbedding g i).top W) ((transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) (baseFiltrationAtDepth G n) := by
  filter_upwards [eventually_base_eq_basis_term_box_erase h hG g i] with n hn
  have o := DigitBlock.opposite_pairs (W := W) (transformedCoordinateBlock evenIndexEmbedding g i)
  rw [hn, o.is_split_along_iff_flat_locus]
  exact FlatLocus.box o (o.is_split_along_iff_flat_locus.mp (DigitBlock.compatible_of_block_supported (basis_coord_fixed_implies_on_block (up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)).2)))
    (o.is_split_along_iff_flat_locus.mp (DigitBlock.compatible_of_generated_away_block (erased_basis_sum_outside_block h hG g i _)))
/-- The basis complement pairs with the base by negative mass, and adjoining it subtracts that mass from the pairing of a block supported filtration. -/
theorem eventual_basis_complement_pairing_shift : ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) ((transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) = -(j * windowLogWidth η) ∧
    ∀ x, (transformedCoordinateBlock evenIndexEmbedding g i).IsFinitelySupportedSubspace x →
      conePairing (baseFiltrationAtDepth G n) (x ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) = conePairing (baseFiltrationAtDepth G n) x - j * windowLogWidth η := by
  filter_upwards [reference_line_compatible_span_pair h hG g i, eventually_base_pairing_full_vector h hG (reduced_basis_image_ne_zero g i)] with n hk hF
  have hp : MetricCone.FlatLocus ((transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) ((transformedCoordinateBlock evenIndexEmbedding g i).top W) (baseFiltrationAtDepth G n) :=
    ((DigitBlock.opposite_pairs _).is_split_along_iff_flat_locus.mp hk).symm
  have := hp; rw [MetricCone.FlatLocus, (even_basis_block_is_coordinate g i).top] at this
  exact ⟨by linarith, fun x hx ↦ by rw [FlatLocus.pairing_sum_le_pairing_box (coordinate_complement_box_full_eq_zero _) (compatible_support_pair_of_supported hx) hp]; linarith⟩
theorem eventually_base_pairing_tail_zero : ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) = 0 :=
  (tail_complement_opposite_and_orthogonal h hG g i).2.mono fun n hn ↦ by rw [← submodule_lift_bot_eq_base h hG]; exact (hn ⊥ bot_le).1
theorem successor_box_tail_eq_basis_top : prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i)) = (transformedCoordinateBlock evenIndexEmbedding g i).top W := by
  rw [(even_basis_block_is_coordinate g i).top]; exact IsDiscriminantCoprimePrime.prepend_box_tail_complement_eq_full h hG (even_basis_eval_uniform g i)
theorem up_pairing_shifted_tail_eq_neg_mass :
    conePairing (G.up (j + 1) (evalEvenResidueVector (basisImage g i))) (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) =
      -(j * windowLogWidth η) := by
  have hu := even_basis_eval_uniform (p := p) g i
  have hp := compatible_support_pair_of_supported (basis_coord_fixed_implies_on_block (up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)).2)
  rw [FlatLocus.pairing_sum_le_pairing_box (coordinate_complement_box_full_eq_zero _) (compatible_support_pair_of_supported (basis_coord_fixed_implies_on_block (tail_complement_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)).2)) hp, cone_pairing_comm,
    (IsDiscriminantCoprimePrime.prepend_pairings_and_box_nonnegative h hG hu).2.1]
  have hm := (IsDiscriminantCoprimePrime.up_filtration_properties h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [MetricCone.FlatLocus, (even_basis_block_is_coordinate g i).top, cone_pairing_comm _ (kernelPartitionFiltration W _)] at hp
  linarith
end SuccessorBasisFiltrations
namespace SuccessorFiltrationRealization
variable (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : IsDigitWeight p γ)
open SuccessorBasisFiltrations
private theorem pairing_box_eq_add_of_flat_locus (x y : W.M.F) : conePairing (x ⊞₂ y) x = radialNorm x ^ 2 + conePairing x y := by
  rw [cone_pairing_comm, conePairing, radial_norm_sq_box, dist_left_box_eq_radial_norm]; ring
omit [W.IsDense] in
theorem embedding_preserves_filtration_norm (u : W.M.F) : radialNorm (O.gradedTarget u) = radialNorm u :=
  O.T.gradedTarget.morphism_filtration_norm u
omit [W.IsDense] in
theorem pairing_le_embedding_pairing (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.gradedTarget u) (O.gradedTarget u') :=
  O.T.gradedTarget.pairing_opposite_add_nonpos u u'
include h hG
theorem line_pairing_nonneg_of_eventual_le {d : DigitVector p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, conePairing (baseFiltrationAtDepth G n) u ≤ conePairing (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ conePairing (O.gradedTarget u) (O.Z.F 1 d) := by
  rw [cone_pairing_comm, O.line_realization_eq_submodule_limit d hd]
  exact O.T.le_low_pairing_of_eventual_bound (line_lift_has_uniform_tails h hG d) u (hu.mono fun n hn ↦ sub_nonneg.2 hn)
theorem special_fiber_line_norm_sq {d : DigitVector p} (hd : d ≠ 0) : radialNorm (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.line_realization_eq_submodule_limit d hd, O.T.norm_sq_shift_eq_rank_difference (line_lift_has_uniform_tails h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [eventually_span_single_le_residue_range d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_pairing, line_lift_norm_sq h hG hd hn, ← cone_pairing_self, base_filtration_self_pairing h hG n, cone_pairing_comm,
    base_pairing_submodule_lift h hG hn]
  ring_nf
theorem projective_measure_real_mass : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.vector_pairing_eq_basis_pairing (IsDigitWeight.const 1) (IsDigitWeight.const 1) (reduced_basis_image_ne_zero (1 : PrimePowerFinitaryAut p j) 0)
  erw [cone_pairing_self, O.special_fiber_line_norm_sq h hG (reduced_basis_image_ne_zero _ 0)] at e
  simp [e, Measure.real]
theorem lifted_vector_is_negligible {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) : O.Z.IsDigitOrthogonal (O.G' a) := by
  refine O.Z.digit_orthogonal_of_pairing_nonneg (fun d hd ↦ O.line_pairing_nonneg_of_eventual_le h hG hd ?_) fun φ hφ ↦ ?_
  · filter_upwards [eventually_base_pairing_lifted_vector h hG ha, eventually_span_single_le_residue_range d, eventually_finsupp_support_subset_range a] with n e hn hs
    exact (e.trans (submodule_lift_pairing_up_vector h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (eventually_finsupp_support_subset_range a))
  have hs := (hn n le_rfl).2
  obtain ⟨opposite_pairs, -, -, -, hSpecialFiberCompatible⟩ := full_extension_opposite_properties h hG (DigitFrameOperations.identity_aut_supported_in_range n)
  have := (opposite_pairs.is_split_along_iff_pairing_sum_zero _).1 (hSpecialFiberCompatible a ha hs)
  rw [fullRangeFiltrationLift, cone_pairing_comm _ (submoduleFiltrationLift G _ n), submodule_lift_pairing_up_vector h hG le_rfl ha hs] at this
  rw [O.dual_realization_eq_embedded_kernel φ hφ, dual_kernel_eq_truncation_of_support h hG hφ fun i hi ↦ (hn i hi).1, truncatedDualKernelFiltration]
  refine le_trans ?_ ((pairing_sum_le_pairing_box _ _ _).trans (O.pairing_le_embedding_pairing _ _))
  rw [cone_pairing_comm, submodule_lift_pairing_up_vector h hG inf_le_right ha hs]
  linarith
theorem embedded_off_residue_is_negligible {y : W.M.F} (hy : HasSupportOffResidueCoordinates p j y) : O.Z.IsDigitOrthogonal (O.gradedTarget y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have hCoordinateSupportsDisjoint : ∀ n, Disjoint (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding n) I := fun n ↦
    disjoint_left.2 (by simp [prefixDigitCoordinates, hoff])
  refine O.Z.digit_orthogonal_of_pairing_nonneg (fun d hd ↦ O.line_pairing_nonneg_of_eventual_le h hG hd ?_) fun φ hφ ↦ ?_
  · filter_upwards [eventually_span_single_le_residue_range d] with n hn
    rw [← submodule_lift_bot_eq_base h hG,
      pairing_eq_zero_of_disjoint_support (hCoordinateSupportsDisjoint n) (submodule_lift_nonnegative_fixed_pairing h hG bot_le).1 (DigitFrameOperations.submodule_lift_supported_even_range h hG bot_le) hI,
      pairing_eq_zero_of_disjoint_support (hCoordinateSupportsDisjoint n) (submodule_lift_nonnegative_fixed_pairing h hG hn).1 (DigitFrameOperations.submodule_lift_supported_even_range h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.dual_realization_eq_embedded_kernel φ hφ, cone_pairing_comm]
  exact (pairing_eq_zero_of_disjoint_support (hCoordinateSupportsDisjoint d₀) (dual_kernel_nonnegative_and_supported h hG hφ).1 ((dual_kernel_nonnegative_and_supported h hG hφ).2 _ fun i hi ↦
    hd₀ i (by simpa using hi)) hI).ge.trans (O.pairing_le_embedding_pairing _ _)
theorem lifted_basis_erased_limit_opposite (g : PrimePowerFinitaryAut p j) (i : ℕ) : ValuedFiltration.IsOppositeFiltration (O.G' (basisImage g i)) (O.erasedBasisLimit g i) := by
  have hV := eventually_base_eq_basis_term_box_erase h hG g i
  have localRenamingAction : IsNonnegSquareIntegrable (baseFiltrationAtDepth G) fun n ↦ basisFiltrationSum G g ((range n).erase i) ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g i)) :=
    (shift_has_uniform_slope_tails (baseFiltrationAtDepth G) 0).congr (hV.mono fun n hn ↦ by rw [box_zero_left, hn, cone_box_comm])
  rw [ValuedFiltration.IsOppositeFiltration, erasedBasisLimit, cone_box_comm, O.T.low_box_embedded_eq_low_box (erased_basis_sum_has_uniform_tails h hG g i) localRenamingAction (hV.mono fun n hn ↦ by
    rw [cone_box_comm, hn, cone_pairing_self, radial_norm_sq_box, pairing_box_eq_add_of_flat_locus, cone_box_comm, pairing_box_eq_add_of_flat_locus, cone_pairing_comm]; ring),
    ← O.T.low_base_eq_zero]
  exact O.T.low_eq_of_eventually_eq localRenamingAction (hV.mono fun n hn ↦ (cone_box_comm _ _).trans hn.symm)
/-- An eventual lower bound for the erased basis pairing minus the base pairing bounds the pairing with the erased limit. -/
theorem le_erased_limit_pairing (g : PrimePowerFinitaryAut p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ conePairing (basisFiltrationSum G g ((range n).erase i)) u - conePairing (baseFiltrationAtDepth G n) u) :
    r ≤ conePairing (O.gradedTarget u) (O.erasedBasisLimit g i) := by
  rw [cone_pairing_comm, erasedBasisLimit]
  exact O.T.le_low_pairing_of_eventual_bound (erased_basis_sum_has_uniform_tails h hG g i) u hu
/-- The lifted basis term and its erased limit are opposite and compatible with embedded outside filtrations, which pair to zero with the lifted term. -/
theorem erased_limit_opposite_with_outside (g : PrimePowerFinitaryAut p j) (i : ℕ) : ValuedFiltration.IsOppositeFiltration (O.G' (basisImage g i)) (O.erasedBasisLimit g i) ∧
    ∀ u, (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W u →
      ValuedFiltration.IsSplitAlongFiltration (O.G' (basisImage g i)) (O.erasedBasisLimit g i) (O.gradedTarget u) ∧ conePairing (O.G' (basisImage g i)) (O.gradedTarget u) = 0 := by
  have opposite_pairs := O.lifted_basis_erased_limit_opposite h hG g i
  refine ⟨opposite_pairs, fun u hu ↦ ?_⟩
  have hLiftedVectorProperties := up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)
  have h₁ := (pairing_block_away_eq_zero hLiftedVectorProperties.1 (basis_coord_fixed_implies_on_block hLiftedVectorProperties.2) hu).ge.trans (O.pairing_le_embedding_pairing _ u)
  have h₂ := O.le_erased_limit_pairing h hG g i ((eventually_line_and_erase_pairing_eq_base h hG hu).mono fun n hn ↦ (sub_eq_zero.2 hn.2).ge)
  have h₃ := opposite_pairs.pairing_opposite_add_nonpos (O.gradedTarget u)
  rw [cone_pairing_comm] at h₃
  exact ⟨(opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by rw [cone_pairing_comm]; linarith), by linarith⟩
theorem embed_successor_eq_up_box_line {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) : O.gradedTarget (prependDigitFiltration G (evalEvenResidueVector a)) = O.G' a ⊞₂ O.Z.F 1 (reduceFinsuppModPrime a) := by
  obtain ⟨g, rfl⟩ := exists_aut_first_basis_eq_of_reduce_ne ha
  have key : ∀ᶠ n in atTop, prependDigitFiltration G (evalEvenResidueVector (basisImage g 0)) ⊞₂ baseFiltrationAtDepth G n =
      submoduleFiltrationLift G (Submodule.span (ZMod p) {reduceFinsuppModPrime (basisImage g 0)}) n ⊞₂ G.up (j + 1) (evalEvenResidueVector (basisImage g 0)) := by
    filter_upwards [eventually_base_fixed_and_eq_basis_sum h hG g, finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g, eventually_gt_atTop 0] with n hV hg h0
    have hReindexedWeightCondition := mem_range.2 h0
    erw [submodule_lift_eq_adapted_sum h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, DigitFrameOperations.selected_successor_sum_eq_conditional,
      hV.2, basisFiltrationSum,
      cone_box_comm, (DigitFrameOperations.pairing_and_box_convolution_at_mem (DigitFrameOperations.basis_coordinates_independent g _)
        (fun k _ ↦ DigitFrameOperations.conditional_successor_nonnegative_fixed h hG (c := False) (DigitFrameOperations.eval_even_basis_uniform g k)) hReindexedWeightCondition
        (DigitFrameOperations.conditional_successor_is_fixed_pair h hG (c' := True) (DigitFrameOperations.eval_even_basis_uniform g 0))).2,
      (DigitFrameOperations.pairing_and_box_convolution_at_mem (DigitFrameOperations.basis_coordinates_independent g _)
        (fun k _ ↦ DigitFrameOperations.conditional_successor_nonnegative_fixed h hG (c := k ∈ ({0} : Finset ℕ))
          (DigitFrameOperations.eval_even_basis_uniform g k)) hReindexedWeightCondition
        (DigitFrameOperations.conditional_successor_is_fixed_pair h hG (c' := False) (DigitFrameOperations.eval_even_basis_uniform g 0))).2]
    exact finset_box_fold_congr_on fun k _ ↦ by split_ifs <;> simp_all [DigitFrameOperations.toRealCoordinates, cone_box_comm]
  have e := O.T.low_box_embedded_eq_low_box (line_lift_has_uniform_tails h hG (reduceFinsuppModPrime (basisImage g 0))) ((shift_has_uniform_slope_tails _ _).congr key) (by
    filter_upwards [key, eventually_span_single_le_residue_range (reduceFinsuppModPrime (basisImage g 0)), eventually_base_pairing_successor_vector h hG ha, eventually_base_pairing_lifted_vector h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, cone_box_comm _ (baseFiltrationAtDepth G n), cone_pairing_comm, pairing_box_eq_add_of_flat_locus, ← cone_pairing_self, base_filtration_self_pairing h hG n, e₁,
      base_pairing_submodule_lift h hG hB, e₂])
  rw [O.line_realization_eq_submodule_limit _ ha, cone_box_comm, e, ← O.T.low_eq_of_eventually_eq (shift_has_uniform_slope_tails _ _) key]
  exact O.T.embedding_eq_low_of_shift _
theorem line_realization_action_eq_reduction (g : PrimePowerFinitaryAut p j) {c : finitaryDigitAutomorphisms p} (hc : ∀ a, c.1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a)) {d : DigitVector p}
    (hd : d ≠ 0) :
    O.T.b.actOnFiltration2 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 ↦ hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.line_realization_eq_submodule_limit _ hd, O.line_realization_eq_submodule_limit _ hcd, O.T.action_on_low_eq_pointwise_action g _ (line_lift_has_uniform_tails h hG d)]
  refine (O.T.low_eq_of_eventually_eq (line_lift_has_uniform_tails h hG (c.1 d)) ?_).symm
  filter_upwards [finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g, eventually_span_single_le_residue_range d] with n hn hB
  rw [even_basis_action_apply, submodule_filtration_lift_equivariant h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r ↦ by rw [← map_smul, c.1.injective.eq_iff]
theorem erased_limit_line_pairing_nonneg (g : PrimePowerFinitaryAut p j) (i : ℕ) {d : DigitVector p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.erasedBasisLimit g i) (O.Z.F 1 d) := by
  have hIntegrability := up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g i)
  have hw := lifted_digit_norm_sq h hG (reduced_basis_image_ne_zero g i)
  have key : ∀ᶠ n in atTop, dist (basisFiltrationSum G g ((range n).erase i)) (baseFiltrationAtDepth G n) = √(j * windowLogWidth η) ∧
      dist (basisFiltrationSum G g ((range n).erase i)) (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * windowLogWidth η) := by
    filter_upwards [eventually_base_eq_basis_term_box_erase h hG g i, finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g, eventually_gt_atTop i,
      eventually_span_single_le_residue_range d] with n hV hn hi hB
    set x := basisFiltrationSum G g ((range n).erase i)
    have h0 : conePairing (G.up (j + 1) (evalEvenResidueVector (basisImage g i))) x = 0 := pairing_block_away_eq_zero hIntegrability.1 (basis_coord_fixed_implies_on_block hIntegrability.2) (erased_basis_sum_outside_block h hG g i _)
    have hxx : radialNorm x ^ 2 = n * (j * windowLogWidth η) - j * windowLogWidth η := by
      have hReferenceConvolutionIdentity := base_filtration_self_pairing h hG (G := G) n; rw [cone_pairing_self, hV, radial_norm_sq_box, h0, hw] at hReferenceConvolutionIdentity; linarith
    have hxV : conePairing x (baseFiltrationAtDepth G n) = radialNorm x ^ 2 := by
      rw [hV, (two_generator_cone_is_additive (G.up (j + 1) (evalEvenResidueVector (basisImage g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, cone_pairing_comm, h0, cone_pairing_self, zero_add]
    have hsum : (n - 1 : ℝ) * (j * windowLogWidth η) ≤ conePairing (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (pairing_finset_box_fold _ _ _)
      rw [sum_congr rfl fun l hl ↦ submodule_lift_pairing_up_vector h hG hB (reduced_basis_image_ne_zero g l)
        (hn.2 l (mem_range.1 (mem_of_mem_erase hl))), sum_const,
        card_erase_of_mem (mem_range.2 hi), card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [dist_sq_eq_norm_sq_sub_pairing, hxx, line_lift_norm_sq h hG hd hB, cone_pairing_comm]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_norm_sq_sub_pairing, hxV, ← cone_pairing_self (baseFiltrationAtDepth G n), base_filtration_self_pairing h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * windowLogWidth η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.erasedBasisLimit g i) _ ≤ _ from O.line_realization_eq_submodule_limit d hd ▸
    O.T.low_dist_le_of_eventually_le (erased_basis_sum_has_uniform_tails h hG g i) (line_lift_has_uniform_tails h hG d) (key.mono fun _ hn ↦ hn.2)) 2
  rw [dist_sq_eq_norm_sq_sub_pairing, show radialNorm (O.erasedBasisLimit g i) = _ from O.T.norm_sq_shift_eq_rank_difference (erased_basis_sum_has_uniform_tails h hG g i)
    (key.mono fun _ hn ↦ hn.1), O.special_fiber_line_norm_sq h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith
theorem image_top_eq_top (g : PrimePowerFinitaryAut p j) (i : ℕ) : O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g i).top W) =
    (O.G' (basisImage g i) ⊞₂ O.Z.F 1 (reduceFinsuppModPrime (basisImage g i))) ⊞₂ O.gradedTarget (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i))) := by
  have hd := reduced_basis_image_ne_zero g i
  rw [← successor_box_tail_eq_basis_top h hG g i, ← embed_successor_eq_up_box_line O h hG hd]
  refine (O.T.embedding_isometric_and_box_of_add ?_).2
  filter_upwards [eventually_base_pairing_full_vector h hG hd, eventually_base_pairing_successor_vector h hG hd, eventually_base_pairing_tail_zero h hG g i] with n a b c
  rw [successor_box_tail_eq_basis_top h hG g i, (even_basis_block_is_coordinate g i).top, a, b, c]; ring
/-- The embedded basis complement splits into the embedded shifted tail complement and shifted successor filtration. -/
theorem embed_basis_complement_split (g : PrimePowerFinitaryAut p j) (i : ℕ) : O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) =
    O.gradedTarget (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) ⊞₂
      O.gradedTarget (prependDigitFiltration G (evalEvenResidueVector (basisImage g i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W) := by
  have hd := reduced_basis_image_ne_zero g i
  have hf := basis_coord_fixed_implies_on_block (prepend_even_eval_nonnegative_fixed h hG hd).2
  have hC := basis_coord_fixed_implies_on_block (tail_complement_eval_nonnegative_fixed h hG hd).2
  have e := box_of_complement_shifted_pair hf hC (successor_box_tail_eq_basis_top h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.embedding_isometric_and_box_of_add ?_).2
  filter_upwards [eventual_basis_complement_pairing_shift h hG g i, eventually_base_pairing_successor_vector h hG hd, eventually_base_pairing_tail_zero h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring
theorem embed_coordinate_tail_neg_eq_dual_erase (i : ℕ) : O.gradedTarget (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W) =
    O.Z.H 1 (lapply i) ⊞₂ O.erasedBasisLimit 1 i := by
  have hd := reduced_basis_image_ne_zero (1 : PrimePowerFinitaryAut p j) i
  have hC := basis_coord_fixed_implies_on_block (tail_complement_eval_nonnegative_fixed h hG hd).2
  have opposite_pairs := O.lifted_basis_erased_limit_opposite h hG 1 i
  have hy := dual_kernel_coordinate_eq_box h hG (D := D) (η := η) (l := l) i
  have off := erased_basis_sum_outside_block h hG 1 i
  have h₁ := O.pairing_le_embedding_pairing (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W)
    (G.up (j + 1) (evalEvenResidueVector (basisImage 1 i)))
  rw [cone_pairing_comm, up_pairing_shifted_tail_eq_neg_mass h hG] at h₁
  have h₂ := O.le_erased_limit_pairing h hG 1 i (r := j * windowLogWidth η)
      (u := tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W) <| by
    filter_upwards [eventual_basis_complement_pairing_shift h hG 1 i, eventually_base_pairing_tail_zero h hG 1 i] with n a c
    rw [FlatLocus.pairing_sum_le_pairing_box (coordinate_complement_box_full_eq_zero _) (compatible_support_pair_of_supported hC) ((DigitBlock.opposite_pairs _).is_split_along_iff_flat_locus.mp
        (DigitBlock.compatible_of_generated_away_block (off (range n)))).symm, a.2 _ hC, c,
      cone_pairing_comm, pairing_block_away_eq_zero (tail_complement_eval_nonnegative_fixed h hG hd).1 hC (off _), cone_pairing_comm,
      pairing_block_away_eq_zero (DigitBlock.replication_bound _).2 (DigitBlock.finitely_supported_top _).2 (off _)]
    linarith
  rw [O.dual_realization_eq_embedded_kernel _ (coordinate_functional_admissible i), hy, ← identity_basis_image, (O.T.embedding_isometric_and_box_of_add (u := G.up _ _) ?_).2, cone_box_comm (O.gradedTarget _),
    opposite_pairs.box_box_opposite_cancel ((opposite_pairs.is_split_along_iff_pairing_sum_zero _).2 (by linarith [opposite_pairs.pairing_opposite_add_nonpos (O.gradedTarget (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W))]))]
  filter_upwards [eventually_base_pairing_dual_kernel_zero h hG (coordinate_functional_admissible i), eventually_base_pairing_lifted_vector h hG hd, eventual_basis_complement_pairing_shift h hG 1 i,
    eventually_base_pairing_tail_zero h hG 1 i] with n a b c e
  rw [identity_basis_image, ← hy, a, ← identity_basis_image, b, c.2 _ hC, e]; ring
include hγ
theorem realization_step_equivariant (g : PrimePowerFinitaryAut p j) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    O.T.b.actOnFiltration2 g (O.Z.F γ (reduceFinsuppModPrime a)) = O.Z.F γ (reduceFinsuppModPrime (g.1 a)) := by
  obtain ⟨c, hc⟩ := exists_reduced_basis_aut g
  obtain ⟨n, hn⟩ := (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).exists
  have hcone := O.Z.profile_pair_mem_closed_conv_cone O.Z (is_pair_fiber_cone_range_two_maps O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduceFinsuppModPrime a) ha
  · exact fun d hd ↦ O.line_realization_action_eq_reduction h hG g hc (by rintro rfl; exact hd (by simp [HasInitialDigitSupport]))
  · intro φ hφ hDualVanishesBeforeCutoff
    show O.T.b.actOnFiltration2 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    obtain ⟨I, hI, hy⟩ := exists_dual_kernel_support_off_prefix h hG hφ hDualVanishesBeforeCutoff
    rw [dual_fixed_by_supported_reduced_aut hn hc hDualVanishesBeforeCutoff, O.dual_realization_eq_embedded_kernel φ hφ, O.T.ultralimit_embedding_equivariant, even_basis_action_apply,
      hy _ _ (finitary_renaming_on_prefix_support evenIndexEmbedding two_le_succ_prime_power hn) hI.symm]
/-- A finitely supported filtration has nonnegative weighted line pairing if the required eventual bound holds for lines outside its support. -/
theorem line_pairing_nonneg_of_supported_bound {i : ℕ} {u : W.M.F} (hu : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding i) u)
    (hz : ∀ d, ¬ HasInitialDigitSupport p i d → ∀ᶠ n in atTop,
      conePairing (baseFiltrationAtDepth G n) u ≤ conePairing (submoduleFiltrationLift G (Submodule.span (ZMod p) {d}) n) u)
    {d : DigitVector p} (hd : d ≠ 0) : 0 ≤ conePairing (O.Z.F γ d) (O.gradedTarget u) := by
  have hcone := O.Z.specialFiberDigitFiltration (is_fiber_cone_pairing_nonneg O.T.mass (O.gradedTarget u)) i ?_ ?_ hγ
  · rw [cone_pairing_comm]; exact hcone.1 d hd
  · exact fun d' hd' ↦
      O.line_pairing_nonneg_of_eventual_le h hG (by rintro rfl; exact hd' (by simp [HasInitialDigitSupport])) (hz d' hd')
  · intro φ hφ hDualVanishesBeforeCutoff
    show 0 ≤ conePairing (O.gradedTarget u) (O.Z.H 1 φ)
    rw [O.dual_realization_eq_embedded_kernel φ hφ]
    obtain ⟨I, hdisj, hc⟩ := exists_dual_kernel_support_off_prefix h hG hφ hDualVanishesBeforeCutoff
    exact ((cone_pairing_comm _ _).trans (pairing_eq_zero_of_disjoint_support hdisj.symm (dual_kernel_nonnegative_and_supported h hG hφ).1 hc hu)).ge.trans (O.pairing_le_embedding_pairing _ _)
theorem sum_pairing_le_pairing {i : ℕ} {u : W.M.F} (hu : IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding i)) u) {d : DigitVector p}
    (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.gradedTarget u) := by
  refine O.line_pairing_nonneg_of_supported_bound h hG hγ (hu.fixed_off_of_depends_on (depends_on_restrict_digit_coordinates _)) (fun d' hd' ↦ ?_) hd
  obtain ⟨a, rfl⟩ := exists_residue_vector_lift (j := j) d'
  obtain ⟨g, hga, hUniformPointwiseBound⟩ := exists_aut_basis_eq_fixing_prefix hd'
  filter_upwards [eventually_line_and_erase_pairing_eq_base h hG (prefix_fixed_outside_later_basis_block hUniformPointwiseBound hu)] with n hn
  exact hga ▸ hn.1.ge
/-- A block supported filtration with eventually vanishing submodule lift pairings has nonnegative pairing with every weighted residue line after embedding. -/
theorem line_pairing_nonneg_of_vanishing_lifts {g : PrimePowerFinitaryAut p j} {i : ℕ} {u : W.M.F} (hu : (transformedCoordinateBlock evenIndexEmbedding g i).IsFinitelySupportedSubspace u)
    (hz : ∀ᶠ n in atTop, ∀ IndicatorTermIndex ≤ residueCoordinateRange p n, conePairing (submoduleFiltrationLift G IndicatorTermIndex n) u = 0) {d : DigitVector p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.gradedTarget u) := by
  obtain ⟨n, hn, hi⟩ := ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and (eventually_gt_atTop i)).exists
  refine O.line_pairing_nonneg_of_supported_bound h hG hγ (block_supported_in_basis_range hn hi hu) (fun d' _ ↦ ?_) hd
  filter_upwards [hz, eventually_span_single_le_residue_range d'] with m hm hB
  rw [← submodule_lift_bot_eq_base h hG, hm _ bot_le, hm _ hB]
/-- A weighted line is compatible with the lifted basis term and its erased limit and pairs to zero with the erased limit. -/
theorem weighted_line_compatible_with_erase (g : PrimePowerFinitaryAut p j) (i : ℕ) {d : DigitVector p} (hd : d ≠ 0) :
    ValuedFiltration.IsSplitAlongFiltration (O.G' (basisImage g i)) (O.erasedBasisLimit g i) (O.Z.F γ d) ∧ conePairing (O.erasedBasisLimit g i) (O.Z.F γ d) = 0 := by
  obtain ⟨hPreservedCondition, hoff⟩ := O.erased_limit_opposite_with_outside h hG g i
  have hApproximationCompatible := O.lifted_vector_is_negligible h hG (reduced_basis_image_ne_zero g i)
  obtain ⟨n, hn, hTorsionOrPointwiseSum⟩ := ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.specialFiberDigitFiltration (is_fiber_cone_of_opposite_pair O.T.mass hPreservedCondition) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (hApproximationCompatible.filtrationEntropyProfile hγ).1 d hd
    rw [cone_pairing_comm] at h0 ⊢
    linarith [(hPreservedCondition.is_split_along_iff_pairing_sum_zero _).1 (hcone.1 d hd)]
  · intro d' hd'
    have hDenominatorCondition : d' ≠ 0 := by rintro rfl; exact hd' (by simp [HasInitialDigitSupport])
    have h0 := (hApproximationCompatible.filtrationEntropyProfile SpecialFiberModel.isDigitWeight_one).1 d' hDenominatorCondition
    have h1 := O.erased_limit_line_pairing_nonneg h hG g i hDenominatorCondition
    rw [cone_pairing_comm] at h0 h1
    exact (hPreservedCondition.is_split_along_iff_pairing_sum_zero _).2 (by linarith [hPreservedCondition.pairing_opposite_add_nonpos (O.Z.F 1 d')])
  · intro φ hφ hDualVanishesBeforeCutoff
    show ValuedFiltration.IsSplitAlongFiltration (O.G' (basisImage g i)) (O.erasedBasisLimit g i) (O.Z.H 1 φ)
    rw [O.dual_realization_eq_embedded_kernel φ hφ]
    obtain ⟨I, hdisj, hCopySupportControl⟩ := exists_dual_kernel_support_off_prefix h hG hφ hDualVanishesBeforeCutoff
    exact (hoff _ (disjoint_support_outside_basis_block hn hTorsionOrPointwiseSum hdisj hCopySupportControl)).1
theorem total_valuation_eq_one (i i' : ℕ) :
    conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (single i' 1 : DigitVector p) ≠ 0 := by simp
  have e₁ : reduceFinsuppModPrime (basisImage (1 : PrimePowerFinitaryAut p j) i) = single i 1 := by rw [identity_basis_image, reduce_residue_basis_vector]
  have hd := reduced_basis_image_ne_zero (1 : PrimePowerFinitaryAut p j) i
  have hS := O.weighted_line_compatible_with_erase h hG hγ 1 i hd'
  have hE := (tail_complement_opposite_and_orthogonal h hG 1 i).2
  have m : conePairing (O.Z.F 1 (single i 1)) (O.Z.F γ (single i' 1)) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
      conePairing (O.Z.F γ (single i' 1)) (O.Z.H 1 (lapply i)) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.vector_pairing_eq_basis_pairing (γ := 1) (γ' := γ) (IsDigitWeight.const 1) hγ hd', O.Z.vector_dual_pairing_eq_if (γ := γ) (γ' := 1) hγ (IsDigitWeight.const 1) (coordinate_functional_admissible i) (by simp)]
      simp
    · rw [O.Z.pairing_F_F_eq_zero_of_independent (γ := 1) (γ' := γ) (IsDigitWeight.const 1) hγ (linear_independent_distinct_basis_pair hi), O.Z.pairing_F_H_eq_zero_of_annihilates (γ := γ) (γ' := 1) hγ (IsDigitWeight.const 1) (coordinate_functional_admissible i) hd' (by simp [hi])]
      simp
  have opposite_pairs : O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).top W) ⊞₂ O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W) = 0 := by
    rw [← (O.T.embedding_isometric_and_box_of_add ?_).2, DigitBlock.opposite_pairs]
    · exact RankedSubspaceSystem.RankPreservingSubspaceMorphism.filtration_action_zero2 _
    filter_upwards [eventual_basis_complement_pairing_shift h hG 1 i, eventually_base_pairing_full_vector h hG hd] with n a b
    rw [DigitBlock.opposite_pairs, cone_pairing_zero_right, (even_basis_block_is_coordinate 1 i).top, b, a.1]; ring
  have t₁ := pairing_sum_le_pairing_box (O.Z.F γ (single i' 1))
    (O.G' (basisImage 1 i) ⊞₂ O.Z.F 1 (reduceFinsuppModPrime (basisImage (1 : PrimePowerFinitaryAut p j) i))) (O.gradedTarget (tailComplementFiltration D η l j (evalEvenResidueVector (basisImage 1 i))))
  have t₂ := pairing_sum_le_pairing_box (O.Z.F γ (single i' 1)) (O.G' (basisImage 1 i))
    (O.Z.F 1 (reduceFinsuppModPrime (basisImage (1 : PrimePowerFinitaryAut p j) i)))
  have n₁ := pairing_sum_le_pairing_box (O.Z.F γ (single i' 1)) (O.Z.H 1 (lapply i) ⊞₂ O.erasedBasisLimit 1 i)
    (O.gradedTarget (prependDigitFiltration G (evalEvenResidueVector (basisImage (1 : PrimePowerFinitaryAut p j) i)) ⊞₂ (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W))
  have n₂ := pairing_sum_le_pairing_box (O.Z.F γ (single i' 1)) (O.Z.H 1 (lapply i)) (O.erasedBasisLimit 1 i)
  rw [← image_top_eq_top O h hG, e₁] at t₁
  rw [e₁, cone_pairing_comm (O.Z.F γ _) (O.Z.F 1 _), m.1] at t₂
  rw [← embed_coordinate_tail_neg_eq_dual_erase O h hG, ← embed_basis_complement_split O h hG] at n₁
  rw [m.2, ← embed_coordinate_tail_neg_eq_dual_erase O h hG] at n₂
  rw [cone_pairing_comm] at hS
  rw [cone_pairing_comm (O.gradedTarget _), cone_pairing_comm (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).negateInput W))]
  constructor <;> linarith [hS.2, ((O.lifted_basis_erased_limit_opposite h hG 1 i).is_split_along_iff_pairing_sum_zero _).1 hS.1, pairing_sum_nonpos_of_box_eq_zero opposite_pairs (O.Z.F γ (single i' 1)),
    O.line_pairing_nonneg_of_vanishing_lifts h hG hγ (basis_coord_fixed_implies_on_block (tail_complement_eval_nonnegative_fixed h hG hd).2) (hE.mono fun n hn _ hB ↦ (hn _ hB).1) hd',
    O.line_pairing_nonneg_of_vanishing_lifts h hG hγ ((block_fixed_set_is_closed_cone (transformedCoordinateBlock evenIndexEmbedding 1 i)).1.box _ (basis_coord_fixed_implies_on_block (prepend_even_eval_nonnegative_fixed h hG hd).2) _ (DigitBlock.finitely_supported_top _).2) (hE.mono fun n hn _ hB ↦ (hn _ hB).2) hd']
theorem totalValuation (g : PrimePowerFinitaryAut p j) (i i' : ℕ) :
    conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g i).top W)) (O.Z.F γ (reduceFinsuppModPrime (basisImage g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    conePairing (O.gradedTarget ((transformedCoordinateBlock evenIndexEmbedding g i).negateInput W)) (O.Z.F γ (reduceFinsuppModPrime (basisImage g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hLineActionTransport : transformedCoordinateBlock evenIndexEmbedding g i = (transformedCoordinateBlock evenIndexEmbedding (1 : PrimePowerFinitaryAut p j) i).move (asymptoticSlope _ evenIndexEmbedding g) := by
    simp only [transformedCoordinateBlock, DigitBlock.move, map_one, mul_one]
  have hd' : reduceFinsuppModPrime (residueBasisVector i' : PrimePowerCoordinateModule p j) ≠ 0 := by rw [reduce_residue_basis_vector]; simp
  obtain ⟨A, B⟩ := O.total_valuation_eq_one h hG hγ i i'
  rw [← inner_prod_map_eq O.T.b g, O.T.ultralimit_embedding_equivariant, even_basis_action_apply, ← (DigitBlock.move_block_filtration_pair _ _).1, ← hLineActionTransport, ← reduce_residue_basis_vector, O.realization_step_equivariant h hG hγ g hd'] at A
  rw [← inner_prod_map_eq O.T.b g, O.T.ultralimit_embedding_equivariant, even_basis_action_apply, ← (DigitBlock.move_block_filtration_pair _ _).2, ← hLineActionTransport, ← reduce_residue_basis_vector, O.realization_step_equivariant h hG hγ g hd'] at B
  exact ⟨A, B⟩
end SuccessorFiltrationRealization
end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}
section
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

namespace SuccessorBasisFiltrations
theorem sum_pairings_le_plane_pairing {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (realPlaceFourierKernel p C z s) u := by
  simpa only [realPlaceFourierKernel, sum_map, Function.leftInverse_invFun (primePointEmbedding (K := PrimeFieldClosure p) p).injective _] using
    sum_pairing_le_projective_conv p (C.map (primePointEmbedding p)) (fun v ↦ z (Function.invFun (primePointEmbedding p) v)) (primePointEmbedding p s) u
theorem standard_projective_line_ne_zero (v : OnePoint (ZMod p)) :
    projectiveLineVector p (single 0 1) (single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [projectiveLineVector] using DFunLike.congr_fun e 1
  | coe s => simpa [projectiveLineVector] using DFunLike.congr_fun e 0
theorem projective_norm_stat_eq_plane_norm_sq {M : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (B : DigitFiltrationModel p M) (c : ℝ≥0) :
    B.fiberNormSq c = radialNorm (realPlaceFourierKernel p univ
      (fun v => B.F (c • 1) (projectiveLineVector p (single 0 1) (single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [DigitFiltrationModel.fiberNormSq, SpecialFiberModel.fiber_congr_on_finset _ fun v _ ↦
    (B.vector_smul_invariant (show IsDigitWeight p 1 from IsDigitWeight.const 1) c (standard_projective_line_ne_zero v)).symm]
theorem two_standard_residue_inputs_uniform : IsLocallyUniform (commonRefinement (evalEvenResidueVector (residueBasisVector 0 : PrimePowerCoordinateModule p j)) (evalEvenResidueVector (residueBasisVector 1 : PrimePowerCoordinateModule p j))) :=
  DigitProbabilityLemmas.locally_uniform_comp_equiv (even_basis_family_uniform (1 : PrimePowerFinitaryAut p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ ↦ ZMod (p ^ (j + 1)))
theorem real_filtration_degree_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : IsDigitWeight p γ) {L : DigitSampleSpace → ZMod (p ^ (j + 1))}
    (hL : IsLocallyUniform L) :
    degreeDefect D η l j c (c • γ) L = c • degreeDefect D η l j 1 γ L := by
  have hp := successor_digit_weight_admissible (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [degreeDefect, degreeDefect, ← (weighted_digits_add_smul_pairing hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [successorDigitWeight, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
/-- Forms the filtration pair in a projective direction using the selected even basis inputs. -/
def projectiveBasisFiltrationPair (G : PrimePowerFiltration W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  indexedStep (fun L ↦ c • prependDigitFiltration G L) (fun L ↦ c • G.up (j + 1) L) (evalEvenResidueVector (residueBasisVector 0)) (evalEvenResidueVector (residueBasisVector 1))

theorem scaled_projective_pair_eq_carryless (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    projectiveBasisFiltrationPair G c v = c • prependDigitFiltration G (evalEvenResidueVector (primePowerProjectiveLineVector j v)) ⊞₂ c • G.up (j + 1) (evalEvenResidueVector (projectiveComplementVector j v)) := by
  rw [eval_projective_line_vector, eval_projective_complement_vector]
  rfl
variable (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
include h hG

/-- The scaled successor plane norm is bounded by the explicit base contribution and the original special fiber norm statistic. -/
theorem scaled_projective_plane_norm_sq_le (c : ℝ≥0) : radialNorm (realPlaceFourierKernel p univ (projectiveBasisFiltrationPair G c) OnePoint.infty) ^ 2 ≤
    2 * ((univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * windowLogWidth η) +
      (D.B evenIndexEmbedding).fiberNormSq c := by
  have one : IsDigitWeight p (1 : ℝ → ℝ≥0) := IsDigitWeight.const 1
  refine (plane_norm_bound_and_equality_case h (one.smul c)
    (fun g E hE ↦ by beta_reduce; rw [smul_comm, (hG.successor_filtration_regular h).eqv g E hE])
    (fun g E hE ↦ by beta_reduce; rw [smul_comm, (lifted_filtration_regular h hG).eqv g E hE])
    (fun L hL ↦ by rw [real_filtration_degree_smul c one hL]; exact (hG.prepend_and_up_equiv_weighted h hL).1.smul c) (fun L hL ↦ by
      have e := real_filtration_degree_smul (D := D) (η := η) (l := l) c (show IsDigitWeight p 0 from IsDigitWeight.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ (hG.prepend_and_up_equiv_weighted h hL).2.smul c) two_standard_residue_inputs_uniform _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [projective_norm_stat_eq_plane_norm_sq,
    (exists_fiber_norm_density _).choose_spec.2.2 _ (D.B evenIndexEmbedding) _ _ (linear_independent_distinct_basis_pair zero_ne_one) _ (one.smul c),
    D.model_measure_eq, D.digit_measure_eq_logDigitMeasure (le_trans (by norm_num) h.seven_le_prime)]
/-- The scaled successor and the scaled lift at a basis coordinate both match the single coefficient model. -/
theorem scaled_successor_and_up_shear_matched (g : PrimePowerFinitaryAut p j) (i : ℕ) (c : ℝ≥0) :
    IsEventuallyShearMatched G g (Finsupp.single i c) (c • prependDigitFiltration G (evalEvenResidueVector (basisImage g i))) ∧
    IsEventuallyShearMatched G g (Finsupp.single i c) (c • G.up (j + 1) (evalEvenResidueVector (basisImage g i))) := by
  rw [← smul_single_one]
  constructor <;> refine IsEventuallyShearMatched.smul h hG ?_ c
  · simpa using eventually_matched_single_of_pairing h hG g i (hG.successor_filtration_regular h).eqv (ϱ := 1) (by simpa using hG.prepend_digit_le_full h)
      (by simpa using fun _ hL ↦ (hG.prepend_pairings_and_box_nonnegative h hL).1)
  · simpa using eventually_matched_single_of_pairing h hG g i (lifted_filtration_regular h hG).eqv (ϱ := 1)
      (by simpa using (hG.up_filtration_properties h j.le_succ).2.2.1)
      (by simpa [cone_pairing_self] using fun L (hL : IsLocallyUniform L) ↦
        hG.radial_norm_sq_eq_weighted_rank_sum h (hL.comp (equal_fiber_sizes_truncate j.le_succ)))
theorem scaled_projective_pair_shear_matched (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    IsEventuallyShearMatched G 1 (single 0 (c : ℝ) + single 1 (c : ℝ)) (projectiveBasisFiltrationPair G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_aut_projective_basis (j := j) v
  have hu := (scaled_successor_and_up_shear_matched h hG g 0 c).1.box h hG (scaled_successor_and_up_shear_matched h hG g 1 c).2
  rw [h0, h1, ← scaled_projective_pair_eq_carryless] at hu
  refine hu.congr h hG (constant_weight_models_eq_of_span_eq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [single_apply] <;> omega
end SuccessorBasisFiltrations

namespace SuccessorFiltrationRealization
variable (O : SuccessorFiltrationRealization D η l G) (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
open SuccessorBasisFiltrations
/-- Convolves the two lifted projective basis vectors and scales the result. -/
def scaledProjectiveBase (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (projectiveComplementVector j v) ⊞₂ O.G' (primePowerProjectiveLineVector j v))
include h hG

private theorem projective_base_eq_scaled_two_coord_base (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.scaledProjectiveBase c v = c • O.gradedTarget (baseFiltrationAtDepth G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := exists_aut_projective_basis (j := j) v
  rw [scaledProjectiveBase, ← h0, ← h1, smul_box_distrib, ← O.T.embedding_preserves_nnreal_smul, ← O.T.embedding_preserves_nnreal_smul, ← (embedding_preserves_matched_geometry h hG O.T
      (subset_closure ⟨_, (scaled_successor_and_up_shear_matched h hG g 1 c).2⟩)
      (subset_closure ⟨_, (scaled_successor_and_up_shear_matched h hG g 0 c).2⟩)).2.1,
    ← smul_box_distrib, O.T.embedding_preserves_nnreal_smul, cone_box_comm, baseFiltrationAtDepth, (by decide : range 2 = {0, 1}),
    lifted_basis_sum_eq_of_span_eq h hG 1 g _ _ hs.symm, basisFiltrationSum,
    basis_convolution_erase g (i := 0) (by simp) fun l ↦ up_even_eval_nonnegative_fixed h hG (reduced_basis_image_ne_zero g l),
    erase_insert (by simp), DigitFrameOperations.finset_box_fold_singleton]

/-- The embedded scaled projective pair splits into its weighted residue line and a negligible base term. -/
theorem embed_projective_pair_eq_line_box_base (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.IsDigitOrthogonal (O.scaledProjectiveBase c v) ∧ O.gradedTarget (projectiveBasisFiltrationPair G c v) =
    O.Z.F (c • 1) (projectiveLineVector p (single 0 1) (single 1 1) v) ⊞₂ O.scaledProjectiveBase c v := by
  obtain ⟨g, h0, h1, -⟩ := exists_aut_projective_basis (j := j) v
  have k := fun i ↦ O.lifted_vector_is_negligible h hG (reduced_basis_image_ne_zero g i)
  have one : IsDigitWeight p (1 : ℝ → ℝ≥0) := IsDigitWeight.const 1
  obtain ⟨φ, hφ, hFunctionalValue⟩ := exists_dual_eval_eq_one (reduced_basis_image_ne_zero g 0)
  have cone := O.Z.is_fiber_cone_digit_orthogonal.cone
  rw [scaledProjectiveBase, scaled_projective_pair_eq_carryless, ← reduce_projective_line_vector (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(embedding_preserves_matched_geometry h hG O.T (subset_closure ⟨_, (scaled_successor_and_up_shear_matched h hG g 0 c).1⟩)
    (subset_closure ⟨_, (scaled_successor_and_up_shear_matched h hG g 1 c).2⟩)).2.1, O.T.embedding_preserves_nnreal_smul, O.embed_successor_eq_up_box_line h hG (reduced_basis_image_ne_zero g 0),
    O.Z.vector_smul_invariant one c (reduced_basis_image_ne_zero g 0)]
  rw [← smul_box_distrib, ← smul_box_distrib]
  exact congrArg _ ((cone_box_comm _ _).trans (((O.Z.opposite_pairs one hφ hFunctionalValue).box_assoc_of_split_along (k 1 _ φ hφ hFunctionalValue)
    (k 0 _ φ hφ hFunctionalValue)).symm.trans (cone_box_comm _ _)))
theorem plane_base_norm_sq_lower_bound (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * windowLogWidth η) ≤ radialNorm (realPlaceFourierKernel p C (O.scaledProjectiveBase c) s) ^ 2 := by
  have hP : j * windowLogWidth η = radialNorm (O.gradedTarget (baseFiltrationAtDepth G 2)) ^ 2 / 2 := by
    rw [O.embedding_preserves_filtration_norm, ← cone_pairing_self, base_filtration_self_pairing h hG]
    norm_num
  have lo := sum_pairings_le_plane_pairing C (O.scaledProjectiveBase c) s (O.gradedTarget (baseFiltrationAtDepth G 2))
  simp only [O.projective_base_eq_scaled_two_coord_base h hG, cone_pairing_smul_left, cone_pairing_self, sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (abs_cone_pairing_le_mul_norm _ _)))),
    sq_nonneg (radialNorm (realPlaceFourierKernel p C (O.scaledProjectiveBase c) s) - C.card * c * radialNorm (O.gradedTarget (baseFiltrationAtDepth G 2)))]
theorem slopeMeasure : O.Z.m = logDigitMeasure p := by
  rw [← D.digit_measure_eq_logDigitMeasure (le_trans (by norm_num) h.seven_le_prime), ← D.model_measure_eq evenIndexEmbedding]
  refine O.Z.measure_eq_of_fiber_norm_sq_le (D.B evenIndexEmbedding) ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.projective_measure_real_mass h hG).trans (by rw [D.model_measure_eq]; exact D.digit_measure_finite_support_mass.2.2.symm))) fun c ↦ ?_
  have one : IsDigitWeight p (1 : ℝ → ℝ≥0) := IsDigitWeight.const 1
  have sp := O.Z.fiber_line_box_eq_box_fibers (linear_independent_distinct_basis_pair zero_ne_one) (one.smul c) univ
    (O.scaledProjectiveBase c) (fun v _ ↦ (O.embed_projective_pair_eq_line_box_base h hG c v).1) OnePoint.infty
  have up := scaled_projective_plane_norm_sq_le h hG c
  have e := embedding_preserves_plane_convolution h hG O.T univ (fun v _ ↦ scaled_projective_pair_shear_matched h hG c v) OnePoint.infty
  rw [← O.embedding_preserves_filtration_norm] at up
  rw [show O.gradedTarget (realPlaceFourierKernel p univ (projectiveBasisFiltrationPair G c) OnePoint.infty) = _ from e,
    SpecialFiberModel.fiber_congr_on_finset _ (fun v _ ↦ (O.embed_projective_pair_eq_line_box_base h hG c v).2), sp.1, radial_norm_sq_box, sp.2] at up
  rw [projective_norm_stat_eq_plane_norm_sq]
  linarith [O.plane_base_norm_sq_lower_bound h hG c univ OnePoint.infty]
end SuccessorFiltrationRealization
end
namespace ProjectiveLimitConstruction
open Module

theorem residue_coordinate_range_mono {d d' : ℕ} (h : d ≤ d') : residueCoordinateRange p d ≤ residueCoordinateRange p d' := DigitFrameOperations.residue_coordinate_range_mono h

theorem mem_residue_range_iff_support {d : ℕ} {v : DigitVector p} : v ∈ residueCoordinateRange p d ↔ v.support ⊆ range d :=
  (mem_supported _ _).trans coe_subset

theorem basis_mem_residue_range {i d : ℕ} (h : i < d) : e p i ∈ residueCoordinateRange p d :=
  mem_residue_range_iff_support.2 <| support_single_subset.trans <| by simpa using h

theorem eventually_mem_residue_coordinate_range (v : DigitVector p) : ∀ᶠ d in atTop, v ∈ residueCoordinateRange p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd ↦ mem_residue_range_iff_support.2 fun _ hi ↦
    mem_range.2 ((le_sup (f := id) hi).trans_lt hd)⟩

instance residue_coordinate_range_module_finite (d : ℕ) : Module.Finite (ZMod p) (residueCoordinateRange p d) := by
  rw [residueCoordinateRange, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

/-- A submodule and a restricted functional kernel span the coordinate range when the submodule contains a vector on which the functional is nonzero. -/
theorem sup_restricted_kernel_eq_range {d : ℕ} {IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)} (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) {φ : DigitCovector p}
    {v : DigitVector p} (statusFlagWeight : v ∈ IndicatorTermIndex) (hφ : φ v ≠ 0) : IndicatorTermIndex ⊔ LinearMap.ker φ ⊓ residueCoordinateRange p d = residueCoordinateRange p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw ↦ ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (IndicatorTermIndex.smul_mem _ statusFlagWeight)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB statusFlagWeight))⟩)
  simp [LinearMap.mem_ker, hφ]

/-- The sum of the two submodule dimensions minus twice the intersection dimension, scaled by log p. -/
def submoduleDimensionGap (IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)) : ℝ :=
  (finrank (ZMod p) IndicatorTermIndex + finrank (ZMod p) otherResidueSubmodule -
    2 * finrank (ZMod p) (IndicatorTermIndex ⊓ otherResidueSubmodule : Submodule (ZMod p) (DigitVector p))) * Real.log p

/-- A filtration is fixed by the tuple of even residue coordinates below the cutoff. -/
abbrev IsFixedByEvenRange (j d : ℕ) (u : W.M.F) : Prop := IsFixedOverVariable (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) u

theorem IsFixedByEvenRange.mono {d d' : ℕ} {u : W.M.F} (h : IsFixedByEvenRange j d u) (hd : d ≤ d') : IsFixedByEvenRange j d' u :=
  IsFixedOverVariable.mono h <| DigitFrameOperations.determined_by_restrict_of_depends_on fun _ _ e ↦ funext fun n ↦
    e n (image_subset_image (range_mono hd) n.2)




section
variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) {G : PrimePowerFiltration W j} (hG : IsDiscriminantCoprimePrime D η l j G)
  {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)} {d₀ d : ℕ}

include h hG

theorem submodule_lift_fixed_by_even_range (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) : IsFixedByEvenRange j d (submoduleFiltrationLift G IndicatorTermIndex d) := (submodule_lift_nonnegative_fixed_pairing h hG hB).2.1

/-- The next cutoff leaves pairings with range fixed filtrations unchanged and adds the new lifted coordinate to their convolutions. -/
private theorem submodule_lift_succ_pairing_and_box (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) {u : W.M.F} (hu : IsFixedByEvenRange j d u) :
    conePairing (submoduleFiltrationLift G IndicatorTermIndex (d + 1)) u = conePairing (submoduleFiltrationLift G IndicatorTermIndex d) u ∧
      submoduleFiltrationLift G IndicatorTermIndex (d + 1) ⊞₂ u = G.up (j + 1) (evalEvenResidueVector (residueBasisVector d)) ⊞₂ (submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ u) := by
  have read := (hG.up_filtration_properties h j.le_succ).1
  have hN : IsNonpositiveOnFixedPoints (G.up (j + 1) (evalEvenResidueVector (residueBasisVector d))) := read.replication_bound _ (DigitFrameOperations.eval_even_basis_uniform 1 d)
  have := box_product_identities_of_indep (DigitFrameOperations.even_basis_vector_indep_of_coord_block (a := d) (t := range d) (by simp)) hN (fun q _ ↦ (cone_pairing_zero_left q).le) (by rwa [box_zero_right])
    (read.eqv.idempotent_fixes_image (DigitFrameOperations.eval_even_basis_uniform 1 d)) (fun g _ ↦ digit_smul_zero g) (submodule_lift_fixed_by_even_range h hG hB) hu
  rw [box_zero_left, cone_pairing_zero_right, zero_add, box_zero_right] at this
  rw [submodule_lift_succ_eq_box_up h hG hB, cone_box_comm (submoduleFiltrationLift G IndicatorTermIndex d)]
  exact this.2

theorem submodule_lift_pairing_stable_in_cutoff (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) {u : W.M.F} (hu : IsFixedByEvenRange j d₀ u) (hd : d₀ ≤ d) :
    conePairing (submoduleFiltrationLift G IndicatorTermIndex d) u = conePairing (submoduleFiltrationLift G IndicatorTermIndex d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(submodule_lift_succ_pairing_and_box h hG (hB.trans (residue_coordinate_range_mono hd)) (IsFixedByEvenRange.mono hu hd)).1, ih]


theorem dist_submodule_lifts_eq_sqrt_dim_gap (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d) :
    dist (submoduleFiltrationLift G IndicatorTermIndex d) (submoduleFiltrationLift G otherResidueSubmodule d) = √(submoduleDimensionGap IndicatorTermIndex otherResidueSubmodule) := by
  have h1 := (submodule_lift_pairing_and_modularity h hG hB hB').1
  have h2 := (submodule_lift_pairing_and_modularity h hG hB hB).1
  have h3 := (submodule_lift_pairing_and_modularity h hG hB' hB').1
  rw [Shukta.MetricCone.cone_pairing_self, inf_idem] at h2 h3
  rw [conePairing] at h1
  exact (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt (by rw [submoduleDimensionGap]; linear_combination h2 + h3 - 2 * h1))

omit [W.IsDense] h hG in
theorem submodule_dimension_gap_nonneg (hB : IndicatorTermIndex ≤ residueCoordinateRange p d) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d) : 0 ≤ submoduleDimensionGap IndicatorTermIndex otherResidueSubmodule := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  refine mul_nonneg ?_ (Real.log_natCast_nonneg p)
  linarith [(Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (@inf_le_left _ _ IndicatorTermIndex otherResidueSubmodule)), (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (@inf_le_right _ _ IndicatorTermIndex otherResidueSubmodule))]

theorem base_pairing_submodule_lift (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) (hd : d₀ ≤ d) :
    conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d₀) = d₀ * (j * windowLogWidth η) := by
  rw [← submodule_lift_bot_eq_base h hG, submodule_lift_pairing_stable_in_cutoff h hG bot_le (submodule_lift_fixed_by_even_range h hG hB) hd, (submodule_lift_pairing_and_modularity h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem base_pairing_box_smaller_lifts_add (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d₀) (hd : d₀ ≤ d) :
    conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d₀ ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d₀) =
      conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d₀) + conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G otherResidueSubmodule d₀) := by
  rw [← submodule_lift_bot_eq_base h hG, submodule_lift_pairing_stable_in_cutoff h hG bot_le ((fixed_over_variable_is_closed_cone _).1.box _ (submodule_lift_fixed_by_even_range h hG hB) _ (submodule_lift_fixed_by_even_range h hG hB')) hd,
    submodule_lift_pairing_stable_in_cutoff h hG bot_le (submodule_lift_fixed_by_even_range h hG hB) hd, submodule_lift_pairing_stable_in_cutoff h hG bot_le (submodule_lift_fixed_by_even_range h hG hB') hd, submodule_lift_bot_eq_base h hG]
  exact base_pairing_submodule_box_add h hG hB hB'

/-- For disjoint submodules at nested cutoffs, convolution gives the join lift with the larger base contribution, and the base pairing is additive. -/
theorem disjoint_lift_box_eq_join_box_base (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d₀) (hCoordinateSupportsDisjoint : IndicatorTermIndex ⊓ otherResidueSubmodule = ⊥)
    (hd : d₀ ≤ d) : submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d₀ = submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) d₀ ⊞₂ baseFiltrationAtDepth G d ∧
    conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d₀) =
      conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G IndicatorTermIndex d) + conePairing (baseFiltrationAtDepth G d) (submoduleFiltrationLift G otherResidueSubmodule d₀) := by
  have one : submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule d₀ = submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) d₀ ⊞₂ baseFiltrationAtDepth G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(submodule_lift_pairing_and_modularity h hG hB hB').2, hCoordinateSupportsDisjoint, submodule_lift_bot_eq_base h hG]
    | succ d hd ih =>
      rw [← submodule_lift_bot_eq_base h hG] at ih ⊢
      rw [(submodule_lift_succ_pairing_and_box h hG (hB.trans (residue_coordinate_range_mono hd)) (IsFixedByEvenRange.mono (submodule_lift_fixed_by_even_range h hG hB') hd)).2, ih,
        cone_box_comm (submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) d₀) (submoduleFiltrationLift G ⊥ (d + 1)),
        (submodule_lift_succ_pairing_and_box h hG bot_le (IsFixedByEvenRange.mono (submodule_lift_fixed_by_even_range h hG (sup_le hB hB')) hd)).2,
        cone_box_comm (submoduleFiltrationLift G ⊥ d)]
  refine ⟨one, ?_⟩
  rw [one, cone_box_comm, Shukta.MetricCone.ConeCalculus.pairing_left_box, ← Shukta.MetricCone.cone_pairing_self, ← submodule_lift_bot_eq_base h hG,
    (submodule_lift_pairing_and_modularity h hG bot_le bot_le).1, (submodule_lift_pairing_and_modularity h hG bot_le (hB.trans (residue_coordinate_range_mono hd))).1, submodule_lift_bot_eq_base h hG,
    base_pairing_submodule_lift h hG (sup_le hB hB') hd, base_pairing_submodule_lift h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem prime_power_identity_supported (d : ℕ) : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (1 : PrimePowerFinitaryAut p j) d := DigitFrameOperations.identity_aut_supported_in_range d


theorem basis_vector_mem_other_parallel_set (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) (hd : d₀ ≤ d) :
    ValuedFiltration.IsSplitAlongFiltration (fullRangeFiltrationLift G d₀) (fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) d₀) (submoduleFiltrationLift G IndicatorTermIndex d) :=
  (full_extension_opposite_properties h hG (DigitFrameOperations.identity_aut_supported_in_range d₀)).2.2.2.1 IndicatorTermIndex d hB hd

theorem lift_pairing_box_opposite_add (hB : IndicatorTermIndex ≤ residueCoordinateRange p d₀) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d₀) (hd : d₀ ≤ d) :
    conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (submoduleFiltrationLift G otherResidueSubmodule d₀ ⊞₂ fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) d₀) =
      conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (submoduleFiltrationLift G otherResidueSubmodule d₀) + conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) d₀) :=
  (full_extension_opposite_properties h hG (DigitFrameOperations.identity_aut_supported_in_range d₀)).1.symm.pairing_sum_le_pairing_box (basis_vector_mem_other_parallel_set h hG hB' le_rfl).symm
    (basis_vector_mem_other_parallel_set h hG hB hd).symm

theorem lift_pairing_larger_shifted_lift_zero (hB : IndicatorTermIndex ≤ otherResidueSubmodule) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p d₀) (hd : d₀ ≤ d) :
    conePairing (submoduleFiltrationLift G IndicatorTermIndex d) (submoduleFiltrationLift G otherResidueSubmodule d₀ ⊞₂ fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  rw [lift_pairing_box_opposite_add h hG hB₀ hB' hd, submodule_lift_pairing_stable_in_cutoff h hG hB₀ (submodule_lift_fixed_by_even_range h hG hB') hd,
    eq_neg_of_add_eq_zero_left ((full_extension_opposite_properties h hG (DigitFrameOperations.identity_aut_supported_in_range d₀)).1.is_split_along_iff_flat_locus.1 (basis_vector_mem_other_parallel_set h hG hB₀ hd)).symm, fullRangeFiltrationLift, submodule_lift_pairing_stable_in_cutoff h hG hB₀ (submodule_lift_fixed_by_even_range h hG le_rfl) hd,
    (submodule_lift_pairing_and_modularity h hG hB₀ hB').1, (submodule_lift_pairing_and_modularity h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end
open RankedSubspaceSystem SubspaceSystem.Hom

section SubspaceSystemAction
variable {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K} {Γ T : Type}

/-- Joins the images of filtration steps along the columns of a matrix. -/
def matrixStepSpan {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    N.Sub κ :=
  ⨆ i, SubspaceSystem.Sub.localFiltrationBoxDefect (fun k ↦ t k i) ((x i).step (α i))

theorem rank_hom_of_unit_rank_preservation {N' : RankedSubspaceSystem.{0} K} (φ : N.toSubspaceSystem.Hom N'.toSubspaceSystem)
    (h : ∀ A : N.Sub Unit, subspaceRank (M := N') (φ.app Unit A) = subspaceRank A) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (x : ι → N.F) (α : ι → ℝ) :
    φ.app κ (matrixStepSpan t x α) = matrixStepSpan t (fun i => mapFiltration φ h (x i)) α := by
  simp only [matrixStepSpan, hom_map_iSup_eq, subspace_hom_app_vector_image, map_filtration_step]
/-- The action preserves the rank of every finite matrix span of steps drawn from the indexed filtration family. -/
def IsMatrixStepRankInvariant (x : T → N.F) (σ : Γ → T → T) : Prop :=
  ∀ (g : Γ) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (a : ι → T) (α : ι → ℝ),
    subspaceRank (matrixStepSpan t (fun i ↦ x (σ g (a i))) α) = subspaceRank (matrixStepSpan t (fun i ↦ x (a i)) α)

private theorem option_step_eq_default_zero_step {x : T → N.F} {o : T} (ho : x o = 0) (c : Option (T × ℝ)) :
    c.elim ⊤ (fun q => (x q.1).step q.2) = (x (c.elim o Prod.fst)).step (c.elim 0 Prod.snd) := by
  cases c with
  | none => simp [ho, ValuedFiltration.zero_filtration_step]
  | some q => rfl

/-- A matrix rank invariant permutation of a generating step family extends to a rank preserving system endomorphism. -/
theorem exists_rank_hom_of_step_invariant {x : T → N.F} {σ : Γ → T → T} (inv : IsMatrixStepRankInvariant x σ) {o : T} (ho : x o = 0)
    (hσ : ∀ g, x (σ g o) = 0)
    (gen : ∀ (ι : Type) [Fintype ι],
      N.generatedSubspaceClosure (Set.range fun q : T × ℝ => (x q.1).step q.2) ι = Set.univ) (g : Γ) :
    ∃ ψ : N.toSubspaceSystem.Hom N.toSubspaceSystem, (∀ τ α, ψ.app Unit ((x τ).step α) = (x (σ g τ)).step α) ∧
      ∀ (ι : Type) [Fintype ι] (A : N.Sub ι), subspaceRank (M := N) (ψ.app ι A) = subspaceRank A := by
  refine (RankedSubspaceSystem.exists_rank_preserving_hom N N (fun c ↦ c.elim ⊤ fun q ↦ (x q.1).step q.2)
    (fun c ↦ c.elim ⊤ fun q ↦ (x (σ g q.1)).step q.2) rfl rfl
    (fun ι _ ↦ Set.eq_univ_of_univ_subset ((gen ι).ge.trans (RankedSubspaceSystem.generatedSubspaceClosure.mono
      (Set.range_subset_iff.2 fun q ↦ generated_mem_generated_closure (.gen ⟨some q, rfl⟩)))))
    fun a t ↦ ?_).imp fun ψ h ↦ ⟨fun τ α ↦ h.1 (some (τ, α)), h.2⟩
  simp only [option_step_eq_default_zero_step ho, option_step_eq_default_zero_step (x := fun τ ↦ x (σ g τ)) (hσ g)]
  exact (inv g t _ _).symm
/-- A group action preserving all step matrix ranks is realized on the ranked subsystem generated by the indexed filtrations. -/
theorem exists_rank_action_on_generated_system [Group Γ] {x : T → N.F} {σ : Γ → T → T} (one : ∀ τ, σ 1 τ = τ)
    (mul : ∀ g h τ, σ (g * h) τ = σ g (σ h τ)) (inv : IsMatrixStepRankInvariant x σ) {o : T}
    (ho : ∀ g, x (σ g o) = 0) :
    ∃ (M₀ : RankedSubspaceSystem.{0} K) (φ : M₀.toSubspaceSystem.Hom N.toSubspaceSystem)
      (hφ : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), subspaceRank (M := N) (φ.app ι S) = subspaceRank S)
      (a : SubspaceSystemAction Γ M₀) (x₀ : T → M₀.F),
      M₀.totalValuation = N.totalValuation ∧ (∀ τ, mapFiltration φ (hφ Unit) (x₀ τ) = x τ) ∧
        ∀ g τ, a.actOnFiltration2 g (x₀ τ) = x₀ (σ g τ) := by
  let 𝒰 : Set (N.Sub Unit) := Set.range fun q : T × ℝ ↦ (x q.1).step q.2
  have hx : ∀ τ, x τ ∈ Set.range (mapFiltration (N.generatedSubsystemInclusion 𝒰) (generated_inclusion_preserves_rank Unit)) := fun τ ↦ by
    rw [range_generated_filtration_map]
    exact fun α ↦ generated_mem_generated_closure (.gen ⟨(τ, α), rfl⟩)
  choose x₀ hx₀ using hx
  have inv₀ : IsMatrixStepRankInvariant x₀ σ := by
    intro g ι κ _ _ t b α
    rw [← generated_inclusion_preserves_rank κ, ← generated_inclusion_preserves_rank κ]
    simpa only [rank_hom_of_unit_rank_preservation _ (generated_inclusion_preserves_rank Unit), hx₀] using inv g t b α
  have hStepsGenerate : ∀ (ι : Type) [Fintype ι],
      (N.gen 𝒰).generatedSubspaceClosure (Set.range fun q : T × ℝ ↦ (x₀ q.1).step q.2) ι = Set.univ := fun ι _ ↦
    gen_closure_eq_univ_of_surj_gens (Set.forall_mem_range.2 fun q ↦
      ⟨_, ⟨q, rfl⟩, congrArg (ValuedFiltration.step · q.2) (hx₀ q.1)⟩)
  have hZeroOrbit : ∀ g, x₀ (σ g o) = 0 := fun g ↦
    (isometry_map_filtration _ _).injective (by rw [hx₀, ho, RankedSubspaceSystem.map_filtration_zero])
  choose ψ hψ pairwise_split using exists_rank_hom_of_step_invariant inv₀ (by simpa only [one] using hZeroOrbit 1) hZeroOrbit hStepsGenerate
  have hmul : ∀ g h, ψ (g * h) = (ψ g).comp (ψ h) := fun g h ↦
    hom_eq_of_agree_on_dense_generators hStepsGenerate (pairwise_split _) (IsRankPreservingHom.comp (pairwise_split h) (pairwise_split g))
      (Set.forall_mem_range.2 fun q ↦ by simp only [subspace_hom_comp_app, hψ, mul])
  exact ⟨N.gen 𝒰, N.generatedSubsystemInclusion 𝒰, generated_inclusion_preserves_rank,
    ⟨⟨ψ, fun _ _ _ ↦ by rw [hom_eq_of_agree_on_dense_generators hStepsGenerate (pairwise_split 1) (IsRankPreservingHom.identityHom _) (Set.forall_mem_range.2 fun q ↦ by simp only [hψ, one, identity_subspace_hom_app]), identity_subspace_hom_app], fun _ _ _ _ _ ↦ by rw [hmul, subspace_hom_comp_app]⟩,
      pairwise_split⟩, x₀, generated_inclusion_preserves_rank.totalValuation.symm, hx₀,
    fun g τ ↦ ValuedFiltration.ext (funext fun α ↦ hψ g τ α)⟩
end SubspaceSystemAction

abbrev Tag (p : ℕ) [Fact p.Prime] : Type := DigitVector p ⊕ {φ : DigitCovector p // IsFiniteNonzeroCovector p φ}

theorem dual_admissible_comp_inv_aut (g : finitaryDigitAutomorphisms p) {φ : DigitCovector p} (h : IsFiniteNonzeroCovector p φ) :
    IsFiniteNonzeroCovector p (φ ∘ₗ g.1.symm.toLinearMap) := by
  refine ⟨fun h0 ↦ h.1 (LinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun h0 (g.1 v)), ?_⟩
  filter_upwards [h.2, (g.2 : ∀ᶠ n in atTop, g.1 (e p n) = e p n)] with n hn hn'
  simp [g.1.symm_apply_eq.2 hn'.symm, hn]
theorem dual_admissible_smul_iff {c : ZMod p} (hc : c ≠ 0) {φ : DigitCovector p} :
    IsFiniteNonzeroCovector p (c • φ) ↔ IsFiniteNonzeroCovector p φ := by
  simp [IsFiniteNonzeroCovector, hc]
theorem coordinate_covector_is_finite (i : ℕ) : IsFiniteNonzeroCovector p (coordinateCovector p i) := by
  refine ⟨fun h ↦ by simpa [coordinateCovector, e] using LinearMap.congr_fun h (e p i),
    eventually_atTop.2 ⟨i + 1, fun n hn ↦ by
      simp [coordinateCovector, e, single_apply, show n ≠ i by omega]⟩⟩
theorem is_finite_covector_add_first_two : IsFiniteNonzeroCovector p (coordinateCovector p 0 + coordinateCovector p 1) := by
  refine ⟨fun h ↦ by simpa [coordinateCovector, e, single_apply] using LinearMap.congr_fun h (e p 0),
    eventually_atTop.2 ⟨2, fun n hn ↦ by
      simp [coordinateCovector, e, single_apply, show n ≠ 0 by omega, show n ≠ 1 by omega]⟩⟩
def Tag.move (g : finitaryDigitAutomorphisms p) : Tag p → Tag p
  | .inl d => .inl (g.1 d)
  | .inr φ => .inr ⟨φ.1 ∘ₗ g.1.symm.toLinearMap, dual_admissible_comp_inv_aut g φ.2⟩


/-- A vector and dual realization pair satisfies the invariance, orthogonality, and convolution laws needed to build a projective system. -/
structure IsProjectiveRealizationPair {N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (F : DigitVector p → N.F) (H : DigitCovector p → N.F) : Prop where
  realization_zero_test_function : F 0 = 0
  inv : IsMatrixStepRankInvariant (Sum.elim F fun φ => H φ.1) Tag.move
  vector_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  covector_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → IsFiniteNonzeroCovector p φ → H (c • φ) = H φ
  mean : (F (e p 0)).slopeMoment = 0
  opposite_pairs : ValuedFiltration.IsOppositeFiltration (F (e p 0)) (H (coordinateCovector p 0))
  basis_vector_pairing_zero : conePairing (F (e p 0)) (F (e p 1)) = 0
  basis_vector_dual_pairing_zero : conePairing (F (e p 0)) (H (coordinateCovector p 1)) = 0
  basis_dual_pairing_zero : conePairing (H (coordinateCovector p 0)) (H (coordinateCovector p 1)) = 0
  vector_basis_shear_box : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  dual_basis_shear_box : H (coordinateCovector p 0 + coordinateCovector p 1) ⊞₂ H (coordinateCovector p 1) = H (coordinateCovector p 0) ⊞₂ H (coordinateCovector p 1)

open Classical in
theorem IsProjectiveRealizationPair.nonempty_projective_system_decomp {N : RankedSubspaceSystem.{0} (PrimeFieldClosure p)} (hN : N.totalValuation = 1) {F : DigitVector p → N.F}
    {H : DigitCovector p → N.F} (h : IsProjectiveRealizationPair F H) :
    ∃ Z : DigitFiltrationModel p N, (∀ d, d ≠ 0 → Z.F 1 d = F d) ∧ ∀ φ, IsFiniteNonzeroCovector p φ → Z.H 1 φ = H φ := by
  obtain ⟨M₀, j, hj, a, x₀, hm, hx, ha⟩ :=
    @exists_rank_action_on_generated_system (PrimeFieldClosure p) _ N (finitaryDigitAutomorphisms p) (Tag p) _ (Sum.elim F fun φ => H φ.1) Tag.move
      (fun τ => by cases τ <;> rfl) (fun _ _ τ => by cases τ <;> rfl) h.inv (.inl 0) fun g => by simp [Tag.move, h.realization_zero_test_function]
  have inj := (isometry_map_filtration j (hj Unit)).injective
  have I : ∀ τ τ', conePairing (x₀ τ) (x₀ τ') =
      conePairing (Sum.elim F (fun φ => H φ.1) τ) (Sum.elim F (fun φ => H φ.1) τ') :=
    fun τ τ' => by rw [← RankedSubspaceSystem.isometric_hom_map_innerProd_eq j (hj Unit), hx, hx]
  let X : ProjectiveDigitRealization a :=
    { F := fun d => x₀ (.inl d)
      H := fun ψ => if hψ : IsFiniteNonzeroCovector p ψ then x₀ (.inr ⟨ψ, hψ⟩) else 0
      vector_equivariant := fun g d _ => ha g (.inl d)
      covector_equivariant := fun g ψ hψ => by simp only [dif_pos hψ, dif_pos (dual_admissible_comp_inv_aut g hψ)]; exact ha g _
      vector_smul_invariant := fun c d hc => inj (by rw [hx, hx]; exact h.vector_smul_invariant c d hc)
      covector_smul_invariant := fun c ψ hc => by
        by_cases hψ : IsFiniteNonzeroCovector p ψ
        · simp only [dif_pos hψ, dif_pos ((dual_admissible_smul_iff hc).2 hψ)]
          exact inj (by rw [hx, hx]; exact h.covector_smul_invariant c ψ hc hψ)
        · simp only [dif_neg hψ, dif_neg (mt (dual_admissible_smul_iff hc).1 hψ)]
      mean := by rw [← RankedSubspaceSystem.isometric_hom_map_mean_eq j (hj Unit), hx]; exact h.mean
      opposite_pairs := by
        simp only [dif_pos (coordinate_covector_is_finite 0)]
        rw [← isometric_hom_orthog_iff j (hj Unit), hx, hx]; exact h.opposite_pairs
      basis_vector_pairing_zero := (I _ _).trans h.basis_vector_pairing_zero
      basis_vector_dual_pairing_zero := by simp only [dif_pos (coordinate_covector_is_finite 1)]; exact (I _ _).trans h.basis_vector_dual_pairing_zero
      basis_dual_pairing_zero := by
        simp only [dif_pos (coordinate_covector_is_finite 0), dif_pos (coordinate_covector_is_finite 1)]
        exact (I _ _).trans h.basis_dual_pairing_zero
      vector_basis_shear_box := inj (by simp only [RankedSubspaceSystem.map_filtration_convolution, hx]; exact h.vector_basis_shear_box)
      dual_basis_shear_box := by
        simp only [dif_pos is_finite_covector_add_first_two, dif_pos (coordinate_covector_is_finite 0), dif_pos (coordinate_covector_is_finite 1)]
        exact inj (by simp only [RankedSubspaceSystem.map_filtration_convolution, hx]; exact h.dual_basis_shear_box) }
  have hm₀ : M₀.totalValuation = 1 := hm.trans hN
  obtain ⟨B⟩ := DigitFiltrations.nonempty_projective_system_decomp hm₀ X
  exact ⟨⟨M₀, hm₀, a, X, B, j, hj⟩, fun d hd => (DigitFiltrationModel.F_one_eq_base_image _ hd).trans (hx (.inl d)),
    fun ψ hψ => (DigitFiltrationModel.H_one_eq_base_image _ hψ).trans ((congrArg _ (dif_pos hψ)).trans (hx _))⟩
end Shukta.DigitFiltrations.ProjectiveLimitConstruction

namespace Shukta.DigitFiltrations.ProjectiveLimitConstruction
open MetricCone CompleteCAT0Space Module ValuedFiltration

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {G : PrimePowerFiltration W j}
  (T : EquivariantRelativeUltralimit (evenBasisAction W j) (baseFiltrationAtDepth G))

/-- Takes the relative ultralimit of the lifts of a residue submodule as the coordinate cutoff grows. -/
def submoduleFiltrationLimit (IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)) : T.N.F := T.low (submoduleFiltrationLift G IndicatorTermIndex)

def integralNodeMatrices (n : ℕ) (IndicatorTermIndex : Submodule (ZMod p) (DigitVector p)) : T.N.F := T.gradedTarget.actOnFiltration2 (submoduleFiltrationLift G IndicatorTermIndex n)

/-- Maps the full extension opposite at the specified cutoff into the relative ultralimit. -/
def embeddedExtensionOpposite (D : SingleDigitFiltrationSystem W) (η l : ℝ) (n : ℕ) : T.N.F := T.gradedTarget.actOnFiltration2 (fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) n)

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)
  {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)} {n : ℕ}

include h hG

private theorem eventually_base_compatible_with_extension (n : ℕ) :
    ∀ᶠ d in atTop, IsSplitAlongFiltration (fullRangeFiltrationLift G n) (fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) n) (baseFiltrationAtDepth G d) := by
  filter_upwards [eventually_ge_atTop n] with d hd
  simpa only [submodule_lift_bot_eq_base h hG] using basis_vector_mem_other_parallel_set h hG (IndicatorTermIndex := ⊥) bot_le hd

theorem full_integral_lift_opposite (n : ℕ) : IsOppositeFiltration (integralNodeMatrices T n (residueCoordinateRange p n)) (embeddedExtensionOpposite T D η l n) :=
  (T.ultralimit_preserves_opposite_pair (full_extension_opposite_properties h hG (prime_power_identity_supported n)).1 (eventually_base_compatible_with_extension h hG n)).1

theorem integral_lift_compatible_with_opposite (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) :
    IsSplitAlongFiltration (integralNodeMatrices T n (residueCoordinateRange p n)) (embeddedExtensionOpposite T D η l n) (integralNodeMatrices T n IndicatorTermIndex) :=
  (T.ultralimit_preserves_opposite_pair (full_extension_opposite_properties h hG (prime_power_identity_supported n)).1 (eventually_base_compatible_with_extension h hG n)).2.1 _ (basis_vector_mem_other_parallel_set h hG hB le_rfl)

theorem submodule_limit_compatible_with_opposite (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) :
    IsSplitAlongFiltration (integralNodeMatrices T n (residueCoordinateRange p n)) (embeddedExtensionOpposite T D η l n) (submoduleFiltrationLimit T IndicatorTermIndex) := by
  refine (T.ultralimit_preserves_opposite_pair (full_extension_opposite_properties h hG (prime_power_identity_supported n)).1 (eventually_base_compatible_with_extension h hG n)).2.2 _ (submodule_lift_has_uniform_tails h hG hB) ?_
  filter_upwards [eventually_ge_atTop n] with d hd
  exact basis_vector_mem_other_parallel_set h hG hB hd

theorem embed_lift_box_extension_opposite (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) :
    T.gradedTarget.actOnFiltration2 (submoduleFiltrationLift G IndicatorTermIndex n ⊞₂ fullExtensionOpposite D η l (1 : PrimePowerFinitaryAut p j) n) = integralNodeMatrices T n IndicatorTermIndex ⊞₂ embeddedExtensionOpposite T D η l n := by
  refine (T.embedding_isometric_and_box_of_add ?_).2
  filter_upwards [eventually_ge_atTop n] with d hd
  simpa only [submodule_lift_bot_eq_base h hG] using lift_pairing_box_opposite_add h hG (IndicatorTermIndex := ⊥) bot_le hB hd

theorem embed_dual_kernel_eq_integral_shift {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hd : ∀ i, n ≤ i → φ (single i 1) = 0) :
    T.gradedTarget.actOnFiltration2 (dualKernelFiltration D η l G φ) = integralNodeMatrices T n (LinearMap.ker φ ⊓ residueCoordinateRange p n) ⊞₂ embeddedExtensionOpposite T D η l n := by
  rw [dual_kernel_eq_truncation_of_support h hG hφ hd]
  exact embed_lift_box_extension_opposite T h hG inf_le_right

theorem submodule_limit_bot_eq_zero : submoduleFiltrationLimit T ⊥ = 0 := by
  rw [submoduleFiltrationLimit, show submoduleFiltrationLift G ⊥ = baseFiltrationAtDepth G from funext fun _ ↦ submodule_lift_bot_eq_base h hG]
  exact T.low_base_eq_zero

/-- The squared distance between the submodule limits is the logarithmically weighted dimension gap. -/
theorem submodule_limits_dist_sq_eq_dim_gap (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) :
    dist (submoduleFiltrationLimit T IndicatorTermIndex) (submoduleFiltrationLimit T otherResidueSubmodule) ^ 2 = submoduleDimensionGap IndicatorTermIndex otherResidueSubmodule := by
  rw [submoduleFiltrationLimit, submoduleFiltrationLimit, T.relative_shift_dist_eq (submodule_lift_has_uniform_tails h hG hB) (submodule_lift_has_uniform_tails h hG hB') (r := √(submoduleDimensionGap IndicatorTermIndex otherResidueSubmodule)) ?_,
    Real.sq_sqrt (submodule_dimension_gap_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop n] with d hd
  have hm := residue_coordinate_range_mono (p := p) hd
  exact ⟨base_pairing_submodule_box_add h hG (hB.trans hm) (hB'.trans hm), dist_submodule_lifts_eq_sqrt_dim_gap h hG (hB.trans hm) (hB'.trans hm)⟩

theorem disjoint_submodule_limits_box_eq_join (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) (hCoordinateSupportsDisjoint : IndicatorTermIndex ⊓ otherResidueSubmodule = ⊥) :
    submoduleFiltrationLimit T IndicatorTermIndex ⊞₂ submoduleFiltrationLimit T otherResidueSubmodule = submoduleFiltrationLimit T (IndicatorTermIndex ⊔ otherResidueSubmodule) := by
  refine T.normalized_embedding_box_shift (submodule_lift_has_uniform_tails h hG hB) (submodule_lift_has_uniform_tails h hG hB') (submodule_lift_has_uniform_tails h hG (sup_le hB hB')) ?_
  filter_upwards [eventually_ge_atTop n] with d hd
  have hm := residue_coordinate_range_mono (p := p) hd
  exact ⟨base_pairing_submodule_box_add h hG (hB.trans hm) (hB'.trans hm),
    (disjoint_lift_box_eq_join_box_base h hG (hB.trans hm) (hB'.trans hm) hCoordinateSupportsDisjoint le_rfl).1⟩

theorem submodule_limit_box_integral_eq_join (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) (hCoordinateSupportsDisjoint : IndicatorTermIndex ⊓ otherResidueSubmodule = ⊥) :
    submoduleFiltrationLimit T IndicatorTermIndex ⊞₂ integralNodeMatrices T n otherResidueSubmodule = integralNodeMatrices T n (IndicatorTermIndex ⊔ otherResidueSubmodule) := by
  have e : ∀ᶠ d in atTop, submoduleFiltrationLift G IndicatorTermIndex d ⊞₂ submoduleFiltrationLift G otherResidueSubmodule n = submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) n ⊞₂ baseFiltrationAtDepth G d := by
    filter_upwards [eventually_ge_atTop n] with d hd
    exact (disjoint_lift_box_eq_join_box_base h hG hB hB' hCoordinateSupportsDisjoint hd).1
  have ha := (shift_has_uniform_slope_tails (baseFiltrationAtDepth G) (submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) n)).congr (e.mono fun _ h ↦ h.symm)
  rw [submoduleFiltrationLimit, integralNodeMatrices, T.low_box_embedded_eq_low_box (submodule_lift_has_uniform_tails h hG hB) ha ?_, T.low_eq_of_eventually_eq ha e, ← T.embedding_eq_low_of_shift]
  · rfl
  filter_upwards [eventually_ge_atTop n] with d hd
  exact (disjoint_lift_box_eq_join_box_base h hG hB hB' hCoordinateSupportsDisjoint hd).2

theorem submodule_limit_pairing_shifted_nonneg (hB : IndicatorTermIndex ≤ otherResidueSubmodule) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) :
    0 ≤ conePairing (submoduleFiltrationLimit T IndicatorTermIndex) (integralNodeMatrices T n otherResidueSubmodule ⊞₂ embeddedExtensionOpposite T D η l n) := by
  rw [← embed_lift_box_extension_opposite T h hG hB']
  refine T.le_low_pairing_of_eventual_bound (submodule_lift_has_uniform_tails h hG (hB.trans hB')) _ ?_
  filter_upwards [eventually_ge_atTop n] with d hd
  rw [lift_pairing_larger_shifted_lift_zero h hG hB hB' hd, ← submodule_lift_bot_eq_base h hG, lift_pairing_larger_shifted_lift_zero h hG bot_le hB' hd, sub_zero]

theorem shifted_integral_lifts_dist_sq (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) :
    dist (integralNodeMatrices T n IndicatorTermIndex ⊞₂ embeddedExtensionOpposite T D η l n) (integralNodeMatrices T n otherResidueSubmodule ⊞₂ embeddedExtensionOpposite T D η l n) ^ 2 = submoduleDimensionGap IndicatorTermIndex otherResidueSubmodule := by
  rw [(full_integral_lift_opposite T h hG n).symm.dist_box_le_sum_dist (integral_lift_compatible_with_opposite T h hG hB).symm (integral_lift_compatible_with_opposite T h hG hB').symm,
    integralNodeMatrices, integralNodeMatrices, (T.embedding_isometric_and_box_of_add (u := submoduleFiltrationLift G IndicatorTermIndex n) (u' := submoduleFiltrationLift G otherResidueSubmodule n) ?_).1, dist_submodule_lifts_eq_sqrt_dim_gap h hG hB hB',
    Real.sq_sqrt (submodule_dimension_gap_nonneg hB hB')]
  filter_upwards [eventually_ge_atTop n] with d hd
  exact base_pairing_box_smaller_lifts_add h hG hB hB' hd

theorem barycenter_pairing_le_projection_add (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) (sup : IndicatorTermIndex ⊔ otherResidueSubmodule = residueCoordinateRange p n) :
    conePairing (integralNodeMatrices T n IndicatorTermIndex ⊞₂ embeddedExtensionOpposite T D η l n) (integralNodeMatrices T n otherResidueSubmodule ⊞₂ embeddedExtensionOpposite T D η l n) = 0 := by
  have hn : ∀ {B}, B ≤ residueCoordinateRange p n → radialNorm (integralNodeMatrices T n B ⊞₂ embeddedExtensionOpposite T D η l n) ^ 2 = submoduleDimensionGap B (residueCoordinateRange p n) :=
    fun hB ↦ by
      rw [radialNorm, ← show integralNodeMatrices T n (residueCoordinateRange p n) ⊞₂ embeddedExtensionOpposite T D η l n = 0 from full_integral_lift_opposite T h hG n]
      exact shifted_integral_lifts_dist_sq T h hG hB le_rfl
  unfold conePairing
  rw [hn hB, hn hB', shifted_integral_lifts_dist_sq T h hG hB hB']
  have := Submodule.finiteDimensional_of_le hB; have := Submodule.finiteDimensional_of_le hB'
  have e := congrArg (Nat.cast (R := ℝ)) (Submodule.finrank_sup_add_finrank_inf_eq IndicatorTermIndex otherResidueSubmodule)
  rw [sup] at e
  push_cast at e
  simp only [submoduleDimensionGap]
  rw [inf_eq_left.2 hB, inf_eq_left.2 hB']
  linear_combination (Real.log p) * e

/-- The convolution of shifted integral lifts is the embedded convolution of the join and meet lifts with two copies of the opposite shift. -/
theorem shifted_integral_lifts_box_modular (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) :
    (integralNodeMatrices T n IndicatorTermIndex ⊞₂ embeddedExtensionOpposite T D η l n) ⊞₂ (integralNodeMatrices T n otherResidueSubmodule ⊞₂ embeddedExtensionOpposite T D η l n) =
      T.gradedTarget.actOnFiltration2 (submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) n ⊞₂ submoduleFiltrationLift G (IndicatorTermIndex ⊓ otherResidueSubmodule) n) ⊞₂ embeddedExtensionOpposite T D η l n ⊞₂
        embeddedExtensionOpposite T D η l n := by
  have o := (full_integral_lift_opposite T h hG n).symm
  have kX := (integral_lift_compatible_with_opposite T h hG hB).symm; have kY := (integral_lift_compatible_with_opposite T h hG hB').symm
  have e : integralNodeMatrices T n otherResidueSubmodule ⊞₂ integralNodeMatrices T n IndicatorTermIndex = T.gradedTarget.actOnFiltration2 (submoduleFiltrationLift G (IndicatorTermIndex ⊔ otherResidueSubmodule) n ⊞₂ submoduleFiltrationLift G (IndicatorTermIndex ⊓ otherResidueSubmodule) n) := by
    rw [cone_box_comm, ← (submodule_lift_pairing_and_modularity h hG hB hB').2]
    refine ((T.embedding_isometric_and_box_of_add ?_).2).symm
    filter_upwards [eventually_ge_atTop n] with d hd
    exact base_pairing_box_smaller_lifts_add h hG hB hB' hd
  rw [← o.box_assoc_of_split_along (o.is_split_along_box kX o.is_split_along_opposite_left) kY,
    cone_box_comm (integralNodeMatrices T n IndicatorTermIndex ⊞₂ embeddedExtensionOpposite T D η l n) (integralNodeMatrices T n otherResidueSubmodule), ← o.box_assoc_of_split_along kY kX, e]

end Shukta.DigitFiltrations.ProjectiveLimitConstruction

namespace Shukta.DigitFiltrations.ProjectiveLimitConstruction
open MetricCone CompleteCAT0Space RankedSubspaceSystem Submodule ValuedFiltration

section MatrixStepSpans

variable {K : Type} [Field K] {N : RankedSubspaceSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_step_span_ite_eq_sup (c : ι → Prop) [DecidablePred c] (t : Matrix κ ι K) (x y : ι → N.F)
    (α : ι → ℝ) : matrixStepSpan t (fun i => if c i then x i else y i) α =
      matrixStepSpan (fun k i => if c i then t k i else 0) x α ⊔
        matrixStepSpan (fun k i => if c i then 0 else t k i) y α := by
  simp only [matrixStepSpan, ← iSup_sup_eq]
  refine iSup_congr fun i ↦ ?_
  split_ifs <;> simp only [SubspaceSystem.Sub.localFiltrationBoxDefect] <;>
    rw [show Matrix.of (fun _ _ ↦ (0 : K)) = (0 : Matrix κ Unit K) by ext; rfl,
      SubspaceSystem.Sub.subspace_map_zero] <;> simp

theorem rank_preserving_hom_matrix_step_span (ψ : N.toSubspaceSystem.Hom N.toSubspaceSystem)
    (hψ : ∀ (ι : Type) [Fintype ι] (S : N.Sub ι), subspaceRank (M := N) (ψ.app ι S) = subspaceRank S) {a b : N.F}
    (o : IsOppositeFiltration a b) (ha : mapFiltration ψ (hψ Unit) a = a) {x y x' y' : ι → N.F}
    (hx : ∀ i, mapFiltration ψ (hψ Unit) (x i) = x' i) (hy : ∀ i, mapFiltration ψ (hψ Unit) (y i) = y' i)
    (k : ∀ i, IsSplitAlongFiltration a b (x i) ∧ IsSplitAlongFiltration a b (y i))
    (k' : ∀ i, IsSplitAlongFiltration a b (x' i) ∧ IsSplitAlongFiltration a b (y' i)) (c : ι → Prop) [DecidablePred c]
    (t : Matrix κ ι K) (α : ι → ℝ) : subspaceRank (matrixStepSpan t (fun i => if c i then x' i else y' i ⊞₂ b) α) =
      subspaceRank (matrixStepSpan t (fun i => if c i then x i else y i ⊞₂ b) α) := by
  have o' : IsOppositeFiltration a (mapFiltration ψ (hψ Unit) b) := ha ▸ RankedSubspaceSystem.opposite_map_filtration ψ _ o
  have hPairingSymmetryRewrite := fun i ↦ RankedSubspaceSystem.isometric_hom_preserves_convolution ψ (hψ Unit) o (k i).1
  have hFiltrationCompatibility := fun i ↦ RankedSubspaceSystem.isometric_hom_preserves_convolution ψ (hψ Unit) o (k i).2
  simp only [ha, hx, hy] at hPairingSymmetryRewrite hFiltrationCompatibility
  rw [← hψ κ (matrixStepSpan t (fun i ↦ if c i then x i else y i ⊞₂ b) α), rank_hom_of_unit_rank_preservation ψ (hψ Unit)]
  simp only [apply_ite (mapFiltration ψ (hψ Unit)), RankedSubspaceSystem.map_filtration_convolution, hx, hy]
  rw [matrix_step_span_ite_eq_sup, matrix_step_span_ite_eq_sup]
  exact rank_comparison_of_common_split o o' x' y' (fun i ↦ ⟨(k' i).1, hPairingSymmetryRewrite i⟩) (fun i ↦ ⟨(k' i).2, hFiltrationCompatibility i⟩) _ _ α α

end MatrixStepSpans

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

theorem map_residue_range_le_of_supported_aut {g : finitaryLinearAutomorphismGroup (ZMod p)} {d : ℕ} (h : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    (residueCoordinateRange p d).map g.1.toLinearMap ≤ residueCoordinateRange p d := by
  conv_lhs => rw [residueCoordinateRange, supported_eq_span_single]
  rw [Submodule.map_span_le]
  rintro _ ⟨i, hi, rfl⟩
  exact mem_residue_range_iff_support.2 (h.2 i (by simpa using hi))

theorem map_residue_range_eq_of_aut_and_inv {g : finitaryLinearAutomorphismGroup (ZMod p)} {d : ℕ} (h : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (h' : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g⁻¹ d) :
    (residueCoordinateRange p d).map g.1.toLinearMap = residueCoordinateRange p d :=
  le_antisymm (map_residue_range_le_of_supported_aut h) fun v statusFlagWeight ↦
    ⟨(g⁻¹).1 v, map_residue_range_le_of_supported_aut h' ⟨v, statusFlagWeight, rfl⟩, g.1.apply_symm_apply v⟩

private theorem span_single_inf_eq_bot_of_dual_values {u v : DigitVector p} {φ : DigitCovector p} (hu : φ u ≠ 0) (statusFlagWeight : φ v = 0) :
    span (ZMod p) {u} ⊓ span (ZMod p) {v} = ⊥ := by
  refine eq_bot_iff.2 fun w ⟨hw, hw'⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hw
  obtain ⟨c', hc⟩ := mem_span_singleton.1 hw'
  have e := congrArg φ hc
  rw [map_smul, map_smul, statusFlagWeight, _root_.smul_zero, smul_eq_mul] at e
  simp [(mul_eq_zero.1 e.symm).resolve_right hu]

def Tag.subtractProfiles (n : ℕ) : Tag p → Submodule (ZMod p) (DigitVector p)
  | .inl d => span (ZMod p) {d}
  | .inr φ => LinearMap.ker φ.1 ⊓ residueCoordinateRange p n

def Tag.BoundedLevel (n : ℕ) : Tag p → Prop
  | .inl d => d ∈ residueCoordinateRange p n
  | .inr φ => ∀ i, n ≤ i → φ.1 (Finsupp.single i 1) = 0

theorem Tag.eventually_tag_supported : ∀ τ : Tag p, ∀ᶠ n in atTop, τ.BoundedLevel n := by
  rintro (d | ⟨φ, hφ⟩)
  · exact eventually_mem_residue_coordinate_range d
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hφ.2
    filter_upwards [eventually_ge_atTop N] with n hd i hi using hN i (hd.trans hi)

theorem Tag.BoundedLevel.sub_le_sum_base_pair {n : ℕ} : ∀ {τ : Tag p}, τ.BoundedLevel n → τ.subtractProfiles n ≤ residueCoordinateRange p n := by
  rintro (d | φ) h
  · exact (span_singleton_le_iff_mem _ _).2 h
  · exact inf_le_right

theorem Tag.tag_submodule_move_eq_map {n : ℕ} {g : finitaryDigitAutomorphisms p} (hg : (residueCoordinateRange p n).map g.1.toLinearMap = residueCoordinateRange p n) :
    ∀ τ : Tag p, (τ.move g).subtractProfiles n = (τ.subtractProfiles n).map g.1.toLinearMap := by
  rintro (d | φ)
  · simp [Tag.move, Tag.subtractProfiles, Submodule.map_span]
  · rw [Tag.move, Tag.subtractProfiles, Tag.subtractProfiles, Submodule.map_inf _ g.1.injective, hg,
      Submodule.map_equiv_eq_comap_symm, LinearMap.ker_comp]

variable {G : PrimePowerFiltration W j} (T : EquivariantRelativeUltralimit (evenBasisAction W j) (baseFiltrationAtDepth G)) [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ}
  (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G)

include h hG

/-- Both the limit and integral realizations commute with the basis action whenever the residue action carries one submodule to the other. -/
theorem submodule_realizations_equivariant {n : ℕ} {g : PrimePowerFinitaryAut p j} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g n) {g' : DigitVector p ≃ₗ[ZMod p] DigitVector p}
    (lift : ∀ a, g' (reduceFinsuppModPrime a) = reduceFinsuppModPrime (g.1 a)) {IndicatorTermIndex otherResidueSubmodule : Submodule (ZMod p) (DigitVector p)}
    (hB : IndicatorTermIndex ≤ residueCoordinateRange p n) (hB' : otherResidueSubmodule ≤ residueCoordinateRange p n) (e : otherResidueSubmodule = IndicatorTermIndex.map g'.toLinearMap) :
    T.b.actOnFiltration2 g (submoduleFiltrationLimit T IndicatorTermIndex) = submoduleFiltrationLimit T otherResidueSubmodule ∧ T.b.actOnFiltration2 g (integralNodeMatrices T n IndicatorTermIndex) = integralNodeMatrices T n otherResidueSubmodule := by
  have hρ : ∀ d, n ≤ d → (evenBasisAction W j).actOnFiltration2 g (submoduleFiltrationLift G IndicatorTermIndex d) = submoduleFiltrationLift G otherResidueSubmodule d := fun d hd ↦ by
    rw [even_basis_action_apply]
    exact submodule_filtration_lift_equivariant h hG (hB.trans (residue_coordinate_range_mono hd)) (DigitFrameOperations.aut_supported_in_larger_range hg hd) fun a ↦ by
      rw [← lift, e]; simp [mem_map_equiv]
  have ev := (eventually_ge_atTop n).mono hρ
  refine ⟨?_, by rw [integralNodeMatrices, integralNodeMatrices, EquivariantRelativeUltralimit.ultralimit_embedding_equivariant, hρ n le_rfl]⟩
  rw [submoduleFiltrationLimit, submoduleFiltrationLimit, T.action_on_low_eq_pointwise_action g _ (submodule_lift_has_uniform_tails h hG hB)]
  exact T.low_eq_of_eventually_eq ((submodule_lift_has_uniform_tails h hG hB').congr (ev.mono fun _ e ↦ e.symm)) ev

/-- At a supporting cutoff a vector tag gives the submodule limit and a dual tag gives the shifted integral lift. -/
theorem tag_realization_eq_of_supported {n : ℕ} : ∀ {τ : Tag p}, τ.BoundedLevel n →
    Sum.elim (fun d => submoduleFiltrationLimit T (span (ZMod p) {d})) (fun φ => T.gradedTarget.actOnFiltration2 (dualKernelFiltration D η l G φ.1)) τ =
      if τ.isLeft then submoduleFiltrationLimit T (τ.subtractProfiles n) else integralNodeMatrices T n (τ.subtractProfiles n) ⊞₂ embeddedExtensionOpposite T D η l n := by
  rintro (d | φ) hb
  · rfl
  · exact embed_dual_kernel_eq_integral_shift T h hG φ.2 hb

theorem line_limit_opposite_dual_of_eval_ne {d : DigitVector p} {φ : DigitCovector p} (hφ : IsFiniteNonzeroCovector p φ) (hd : φ d ≠ 0) :
    IsOppositeFiltration (submoduleFiltrationLimit T (span (ZMod p) {d})) (T.gradedTarget.actOnFiltration2 (dualKernelFiltration D η l G φ)) := by
  obtain ⟨n, hn, hb⟩ := ((eventually_mem_residue_coordinate_range d).and (Tag.eventually_tag_supported (.inr ⟨φ, hφ⟩))).exists
  have hB := (span_singleton_le_iff_mem _ _).2 hn
  have o := full_integral_lift_opposite T h hG n
  rw [embed_dual_kernel_eq_integral_shift T h hG hφ hb]; show _ ⊞₂ _ = 0
  rw [← o.symm.box_assoc_of_split_along (submodule_limit_compatible_with_opposite T h hG hB).symm (integral_lift_compatible_with_opposite T h hG inf_le_right).symm,
    submodule_limit_box_integral_eq_join T h hG hB inf_le_right (eq_bot_iff.2 ?_), sup_restricted_kernel_eq_range hB (mem_span_singleton_self d) hd]
  · exact o
  rintro v ⟨statusFlagWeight, hv', -⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 statusFlagWeight
  simp_all [LinearMap.mem_ker]

/-- The line limits and embedded kernel filtrations satisfy the projective realization axioms. -/
theorem limit_pair_is_projective_realization :
    IsProjectiveRealizationPair (fun d => submoduleFiltrationLimit T (span (ZMod p) {d})) fun φ => T.gradedTarget.actOnFiltration2 (dualKernelFiltration D η l G φ) := by
  have z : 0 < 2 := two_pos
  have w : 1 < 2 := one_lt_two
  have hb : ∀ k, k < 2 → ∀ i, 2 ≤ i → coordinateCovector p k (single i 1) = 0 :=
    fun k hk i hi ↦ (coordinate_covector_apply_basis k i).trans (if_neg (by omega))
  have H0 := embed_dual_kernel_eq_integral_shift T h hG (coordinate_covector_is_finite 0) (hb 0 z)
  have H1 := embed_dual_kernel_eq_integral_shift T h hG (coordinate_covector_is_finite 1) (hb 1 w)
  have hDualSumIntegralFormula := embed_dual_kernel_eq_integral_shift T h hG is_finite_covector_add_first_two (n := 2) fun i hi ↦ by
    simp [hb 0 z i hi, hb 1 w i hi]
  have m : ∀ i, i < 2 → span (ZMod p) {e p i} ≤ residueCoordinateRange p 2 :=
    fun i hi ↦ (span_singleton_le_iff_mem _ _).2 (basis_mem_residue_range hi)
  have hOtherBasisInCoordinateKernel : ∀ i k, i ≠ k → k < 2 → e p k ∈ LinearMap.ker (coordinateCovector p i) ⊓ residueCoordinateRange p 2 :=
    fun i k hik hk ↦ ⟨by simp [LinearMap.mem_ker, coordinate_covector_apply_basis, hik], basis_mem_residue_range hk⟩
  have hSecondRestrictedKernelsJoin := sup_restricted_kernel_eq_range inf_le_right (hOtherBasisInCoordinateKernel 0 1 zero_ne_one w) (φ := coordinateCovector p 1) (by simp [coordinate_covector_apply_basis])
  have hCoordinateSupportsDisjoint := span_single_inf_eq_bot_of_dual_values (φ := coordinateCovector p 0) (u := e p 0) (v := e p 1) (by simp [coordinate_covector_apply_basis])
    (by simp [coordinate_covector_apply_basis])
  have hOrthogonalConvolutionTerm : conePairing (submoduleFiltrationLimit T (span (ZMod p) {e p 0})) (submoduleFiltrationLimit T (span (ZMod p) {e p 1})) = 0 := by
    have hn : ∀ {B}, B ≤ residueCoordinateRange p 2 → radialNorm (submoduleFiltrationLimit T B) ^ 2 = submoduleDimensionGap B ⊥ := fun hB ↦ by
      rw [radialNorm, ← submodule_limit_bot_eq_zero T h hG]; exact submodule_limits_dist_sq_eq_dim_gap T h hG hB bot_le
    unfold conePairing
    rw [hn (m 0 z), hn (m 1 w), submodule_limits_dist_sq_eq_dim_gap T h hG (m 0 z) (m 1 w)]
    simp only [submoduleDimensionGap]
    rw [inf_bot_eq, inf_bot_eq, hCoordinateSupportsDisjoint, finrank_bot]
    push_cast; ring
  refine ⟨?_, ?_, fun c d hc ↦ ?_, fun c φ hc hφ ↦ ?_, ?_,
    line_limit_opposite_dual_of_eval_ne T h hG (coordinate_covector_is_finite 0) (by simp [coordinate_covector_apply_basis]), hOrthogonalConvolutionTerm, ?_, ?_, ?_, ?_⟩
  · rw [span_singleton_eq_bot.2 rfl, submodule_limit_bot_eq_zero T h hG]
  · intro g ι κ _ _ t a α
    obtain ⟨n, ha, ha', hi, hi'⟩ := ((eventually_all.2 fun i ↦ Tag.eventually_tag_supported (a i)).and
      ((eventually_all.2 fun i ↦ Tag.eventually_tag_supported (Tag.move g (a i))).and
      ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (⟨g.1, g.2⟩ : finitaryLinearAutomorphismGroup (ZMod p))).and
        (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound (⟨g.1, g.2⟩ : finitaryLinearAutomorphismGroup (ZMod p))⁻¹)))).exists
    have hCoordinateRangeMap := map_residue_range_eq_of_aut_and_inv hi hi'
    obtain ⟨b, -, hb, hl⟩ := exists_surjective_finitary_mod_prime (p := p) (n := j)
    obtain ⟨G', hG', hTorsionOrPointwiseSum⟩ := hl _ n hi
    have lift : ∀ a, g.1 (reduceFinsuppModPrime a) = reduceFinsuppModPrime (G'.1 a) := fun a ↦ by rw [← hb, hG']
    have s := fun i ↦ (ha i).sub_le_sum_base_pair
    have s' := fun i ↦ (ha' i).sub_le_sum_base_pair
    have mv := fun i ↦ submodule_realizations_equivariant T h hG hTorsionOrPointwiseSum lift (s i) (s' i) (Tag.tag_submodule_move_eq_map hCoordinateRangeMap (a i))
    have left : ∀ τ : Tag p, (τ.move g).isLeft = τ.isLeft := by rintro (_ | _) <;> rfl
    have pe' := fun i ↦ tag_realization_eq_of_supported T h hG (ha' i)
    simp only [left] at pe'
    simp only [fun i ↦ tag_realization_eq_of_supported T h hG (ha i), pe']
    exact rank_preserving_hom_matrix_step_span (T.b.hom G') (T.b.subspaceRank G') (full_integral_lift_opposite T h hG n)
      (submodule_realizations_equivariant T h hG hTorsionOrPointwiseSum lift le_rfl le_rfl hCoordinateRangeMap.symm).2 (fun i ↦ (mv i).1) (fun i ↦ (mv i).2)
      (fun i ↦ ⟨submodule_limit_compatible_with_opposite T h hG (s i), integral_lift_compatible_with_opposite T h hG (s i)⟩)
      (fun i ↦ ⟨submodule_limit_compatible_with_opposite T h hG (s' i), integral_lift_compatible_with_opposite T h hG (s' i)⟩)
      (fun i ↦ (a i).isLeft = true) t α
  · rw [span_singleton_smul_eq (isUnit_iff_ne_zero.2 hc)]
  · obtain ⟨n, hd⟩ := (Tag.eventually_tag_supported (.inr ⟨φ, hφ⟩ : Tag p)).exists
    have hd : ∀ i, n ≤ i → φ (single i 1) = 0 := hd
    rw [embed_dual_kernel_eq_integral_shift T h hG ((dual_admissible_smul_iff hc).2 hφ) (fun i hi ↦ by simp [hd i hi]), embed_dual_kernel_eq_integral_shift T h hG hφ hd,
      LinearMap.ker_smul _ _ hc]
  · refine T.low_mean_eq_eventual_mean_sub (submodule_lift_has_uniform_tails h hG (m 0 z)) ?_
    filter_upwards [eventually_ge_atTop 2] with d hd
    have h0 := (submodule_lift_nonnegative_fixed_pairing h hG (IndicatorTermIndex := ⊥) (d := d) bot_le).1; rw [submodule_lift_bot_eq_base h hG] at h0
    rw [(submodule_lift_nonnegative_fixed_pairing h hG ((m 0 z).trans (residue_coordinate_range_mono hd))).1.slopeMoment, h0.slopeMoment, sub_zero]
  · have o := line_limit_opposite_dual_of_eval_ne T h hG (coordinate_covector_is_finite 1) (d := e p 1) (by simp [coordinate_covector_apply_basis])
    have n0 := submodule_limit_pairing_shifted_nonneg T h hG ((span_singleton_le_iff_mem _ _).2 (hOtherBasisInCoordinateKernel 1 0 one_ne_zero z)) inf_le_right
    rw [← H1] at n0
    linarith [o.pairing_opposite_add_nonpos (submoduleFiltrationLimit T (span (ZMod p) {e p 0}))]
  · rw [H0, H1]
    exact barycenter_pairing_le_projection_add T h hG inf_le_right inf_le_right hSecondRestrictedKernelsJoin
  · rw [disjoint_submodule_limits_box_eq_join T h hG ((span_singleton_le_iff_mem _ _).2 (add_mem (basis_mem_residue_range z) (basis_mem_residue_range w))) (m 1 w) (span_single_inf_eq_bot_of_dual_values (φ := coordinateCovector p 0) (by simp [coordinate_covector_apply_basis]) (by simp [coordinate_covector_apply_basis])),
      disjoint_submodule_limits_box_eq_join T h hG (m 0 z) (m 1 w) hCoordinateSupportsDisjoint]
    congr 1
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [span_singleton_le_iff_mem]
    · exact add_mem (mem_sup_left (mem_span_singleton_self _)) (mem_sup_right (mem_span_singleton_self _))
    · simpa using sub_mem (mem_sup_left (mem_span_singleton_self (e p 0 + e p 1))) (mem_sup_right (mem_span_singleton_self (e p 1)))
  · have hFirstRestrictedKernelsJoin := (sup_comm _ _).trans (sup_restricted_kernel_eq_range inf_le_right (hOtherBasisInCoordinateKernel 1 0 one_ne_zero z)
      (φ := coordinateCovector p 0 + coordinateCovector p 1) (by simp [coordinate_covector_apply_basis]))
    have hCoordinateDisjointness : LinearMap.ker (coordinateCovector p 0 + coordinateCovector p 1) ⊓ residueCoordinateRange p 2 ⊓ (LinearMap.ker (coordinateCovector p 1) ⊓ residueCoordinateRange p 2)
        = LinearMap.ker (coordinateCovector p 0) ⊓ residueCoordinateRange p 2 ⊓ (LinearMap.ker (coordinateCovector p 1) ⊓ residueCoordinateRange p 2) := by
      ext; aesop
    rw [hDualSumIntegralFormula, H1, H0, shifted_integral_lifts_box_modular T h hG inf_le_right inf_le_right,
      shifted_integral_lifts_box_modular T h hG inf_le_right inf_le_right, hFirstRestrictedKernelsJoin, hSecondRestrictedKernelsJoin, hCoordinateDisjointness]

end Shukta.DigitFiltrations.ProjectiveLimitConstruction

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

variable [W.IsDense] {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}
/-- An admissible digit filtration has a successor realization in a relative ultralimit. -/
theorem nonempty_successor_realization (h : FlatLocus p η l) (hG : IsDiscriminantCoprimePrime D η l j G) : Nonempty (SuccessorFiltrationRealization D η l G) := by
  obtain ⟨T⟩ := nonempty_equivariant_relative_ultralimit (D.B evenIndexEmbedding).total_valuation_eq_total_mass _ _ fun g ↦ (eventually_base_fixed_and_eq_basis_sum h hG g).mono fun _ ↦ And.left
  obtain ⟨Z, hF, hH⟩ := (ProjectiveLimitConstruction.limit_pair_is_projective_realization T h hG).nonempty_projective_system_decomp T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {D : SingleDigitFiltrationSystem W} {η l : ℝ} {G : PrimePowerFiltration W j}

structure SuccessorFiltrationRealization.Lift (O : SuccessorFiltrationRealization D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : PrimePowerFiltration W (j + 1)) : Prop where
  filtrationEntropyProfile : IsDigitWeight p γ
  is_equivariant_replication_family : IsEquivariantReplicationFamily q
  le : Le q fun E => ϱ • kernelPartitionFiltration W E
  pairing_up_eq_scaled_base_mass : ∀ L, IsLocallyUniform L → conePairing (q L) (G.up (j + 1) L) = ϱ * (j * windowLogWidth η)
  gradedTarget : O.gradedTarget (q (evalEvenResidueVector (residueBasisVector 0))) = ϱ • O.G' (residueBasisVector 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  tendsto_of_approximation : ∀ L, IsLocallyUniform L → IsReductionCompatible (truncationSumFiltration W (j + 1) L) (q L) (degreeDefect D η l j ϱ γ L)

end Shukta.DigitFiltrations

namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ}

section IsLocallyUniform

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : DigitSampleSpace → Γ} {E' secondReferenceInput : DigitSampleSpace → Δ}

theorem IsLocallyUniform.conj (h₀ : IsLocallyUniform E₀) (h : IsLocallyUniform E) : ∃ g : DigitRenamingGroup, DigitFiltrations.renameDigits g E₀ = E :=
  conj' h₀.1 h.1 fun c ↦ (h₀.2 c).trans (h.2 c).symm

theorem IsLocallyUniform.exists_rename_pair_of_same_law (h₀ : IsLocallyUniform (commonRefinement E₀ secondReferenceInput)) (h : IsLocallyUniform (commonRefinement E E')) :
    ∃ g : DigitRenamingGroup, DigitFiltrations.renameDigits g E₀ = E ∧ DigitFiltrations.renameDigits g secondReferenceInput = E' :=
  DigitProbabilityLemmas.exists_rename_pair_of_same_law h₀.1 h.1 fun c ↦ (h₀.2 c).trans (h.2 c).symm

theorem IsLocallyUniform.joint_uniform_fst (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform E := (locally_uniform_pair_iff.1 h).1

theorem IsLocallyUniform.snd (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform E' := (locally_uniform_pair_iff.1 h).2.1

theorem IsLocallyUniform.indep_generated_of_disjoint_supports (h : IsLocallyUniform (commonRefinement E E')) : Indep E E' := (locally_uniform_pair_iff.1 h).2.2

theorem IsLocallyUniform.swap (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform (commonRefinement E' E) :=
  h.comp (equal_fiber_sizes_of_equiv (Equiv.prodComm Γ Δ))

theorem IsLocallyUniform.shearTransform (h : IsLocallyUniform (commonRefinement E E')) (e : Δ → Γ ≃ Γ) :
    IsLocallyUniform (commonRefinement (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := locally_uniform_pair_iff.1 h
  let ⟨v, w⟩ := i.shearTransform u e
  locally_uniform_pair_iff.2 ⟨v, u', w⟩

theorem IsLocallyUniform.joint_uniform_add_fiberwise [AddCommGroup Γ] (h : IsLocallyUniform (commonRefinement E E')) (κ : Δ → Γ) :
    IsLocallyUniform (commonRefinement (fun ω => E ω + κ (E' ω)) E') :=
  h.shearTransform fun d ↦ Equiv.addRight (κ d)

theorem IsLocallyUniform.uniform_fin_two_tuple_of_pair {E' : DigitSampleSpace → Γ} (h : IsLocallyUniform (commonRefinement E E')) : IsLocallyUniform fun ω α => ![E, E'] α ω := by
  convert h.comp (equal_fiber_sizes_of_equiv (piFinTwoEquiv fun _ ↦ Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem IsLocallyUniform.exists_block_of_uniform (h : IsLocallyUniform E) : ∃ B : DigitBlock, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.exists_lift_of_slice_tuple_mem_up (Z := fun _ ↦ ()) (indep_of_disjoint_coordinate_support hI (I' := ∅) (fun _ _ _ ↦ rfl)
    (disjoint_empty_right _))).imp fun _ b ↦ b.1

variable {K : Type} [Field K] {W : FilteredSubspaceSystem K} {x y : (DigitSampleSpace → Γ) → W.M.F}

theorem Eqv.cone_pairing_eq_joint_moment (hx : Eqv x) (hy : Eqv y) (h₀ : IsLocallyUniform E₀) (h : IsLocallyUniform E) :
    conePairing (x E) (y E) = conePairing (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, pairing_smul_eq]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE ↦ by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE ↦ by
  rw [smul_box_eq, hx g E hE, hy g E hE]

theorem Le.sub_smul_le [AddCommGroup Γ] (hx : Le x x) {ϱ shiftLevelAlt : ℝ≥0} (hShiftNonneg : ϱ ≤ shiftLevelAlt) :
    Le (fun E => ϱ • x E) fun E => shiftLevelAlt • x E := fun E E' hE ↦ by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hShiftNonneg
  simp only
  rw [← box_ray_shift_add, ← box_ray_shift_add, ← smul_box_distrib, ← smul_box_distrib, hx E E' hE]

end IsLocallyUniform

private theorem even_basis_block_top_eq_full (g : PrimePowerFinitaryAut p j) (l : ℕ) : (transformedCoordinateBlock evenIndexEmbedding g l).top W = kernelPartitionFiltration W (evalEvenResidueVector (basisImage g l)) := by
  unfold DigitBlock.top kernelPartitionFiltration
  rw [even_basis_block_is_coordinate]

open SuccessorBasisFiltrations

namespace LiftBasisCoordinates

theorem lowest_digit_eq_reduction (x : ZMod (p ^ (j + 1))) :
    zmodBaseDigit p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [zmodBaseDigit]

theorem reduced_standard_basis_ne_zero (i : ℕ) : reduceFinsuppModPrime (residueBasisVector i : PrimePowerCoordinateModule p j) ≠ 0 := by simp [reduce_residue_basis_vector]

theorem transformed_even_eval_uniform (g : PrimePowerFinitaryAut p j) (i : ℕ) : IsLocallyUniform (evalEvenResidueVector (basisImage g i)) := eval_even_vector_uniform_of_reduction_ne (reduced_basis_image_ne_zero g i)

theorem standard_even_eval_uniform (i : ℕ) : IsLocallyUniform (evalEvenResidueVector (residueBasisVector i : PrimePowerCoordinateModule p j)) := eval_even_vector_uniform_of_reduction_ne (reduced_standard_basis_ne_zero i)

theorem even_basis_first_pair_uniform (g : PrimePowerFinitaryAut p j) : IsLocallyUniform (commonRefinement (evalEvenResidueVector (basisImage g 0)) (evalEvenResidueVector (basisImage g 1))) := by
  obtain ⟨c, hc⟩ := exists_reduced_basis_aut g
  have li := (linear_independent_distinct_basis_pair (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := uniform_digit_forms_of_indep_reduction evenIndexEmbedding ![basisImage g 0, basisImage g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, reduce_residue_basis_vector])
  exact this.comp (equal_fiber_sizes_of_equiv (piFinTwoEquiv _))

/-- Two vectors with independent reductions extend to the first two basis images of a finitary automorphism. -/
theorem exists_aut_first_two_of_reduce_indep {a b : PrimePowerCoordinateModule p j} (h : LinearIndependent (ZMod p) ![reduceFinsuppModPrime a, reduceFinsuppModPrime b]) :
    ∃ g : PrimePowerFinitaryAut p j, basisImage g 0 = a ∧ basisImage g 1 = b := by
  obtain ⟨g, hg⟩ := exists_finitary_map_standard_frame ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end LiftBasisCoordinates

open LiftBasisCoordinates

theorem Eqv.equivariance_eval_even_vector {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) (g : PrimePowerFinitaryAut p j) {a : PrimePowerCoordinateModule p j} (ha : reduceFinsuppModPrime a ≠ 0) :
    asymptoticSlope _ evenIndexEmbedding g • x (evalEvenResidueVector a) = x (evalEvenResidueVector (g.1 a)) := by
  rw [hx _ _ (eval_even_vector_uniform_of_reduction_ne ha), finitary_rename_digit_linear_form evenIndexEmbedding (two_le_succ_prime_power (p := p) (j := j))]

theorem Eqv.equivariant_other_coord_outside_block [W.IsDense] {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) (g : PrimePowerFinitaryAut p j) {i i' : ℕ}
    (h : i ≠ i') : (transformedCoordinateBlock evenIndexEmbedding g i).IsOffDivisor W (x (evalEvenResidueVector (basisImage g i'))) := by
  have u := transformed_even_eval_uniform (1 : PrimePowerFinitaryAut p j) i'
  have e : x (evalEvenResidueVector (basisImage g i')) = asymptoticSlope _ evenIndexEmbedding g • x (evalEvenResidueVector (basisImage 1 i')) :=
    (hx.equivariance_eval_even_vector g (reduced_basis_image_ne_zero 1 i')).symm
  rw [e, DigitBlock.IsOffDivisor, transformedCoordinateBlock, inv_smul_smul]
  refine ((hx.idempotent_fixes_image u).fixed_off_of_depends_on (I := {digitCoordinate (p ^ (j + 1)) (evenIndexEmbedding i')}) fun ω ω' hω ↦ ?_).complCoordPartition
    (disjoint_singleton.2 fun e ↦ h (evenIndexEmbedding.injective (congrArg Prod.snd e)))
  rw [identity_basis_image, evalEvenResidueVector, residueBasisVector, digit_linear_form_single_one]
  unfold tensorFunctional
  rw [hω _ (by simp)]

namespace LiftBasisCoordinates

theorem convolution_eq_box_of_support_pair {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : finsetBoxFold s u = u a ⊞₂ u b := by
  have hs' := subset_singleton_iff.1 (subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← insert_erase ha, h]
    · rw [hu b fun hb ↦ by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [finsetBoxFold, MetricCone.box_zero_right]
    · have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
        (toList_insert (by simpa using hab)).trans (by rw [toList_singleton])
      rcases List.pair_perm.mp hp.symm with h | h <;> simp [finsetBoxFold, h, MetricCone.box_zero_right]
      exact MetricCone.cone_box_comm _ _
  · rw [erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [finsetBoxFold, hu, hab, MetricCone.box_zero_right, MetricCone.box_zero_left]

theorem signed_filtration_of_nonneg {X : Type} [MetricSpace X] [MetricCone X] [CompleteCAT0Space X] (n n' : X) (c : ℝ≥0) :
    realizeFiltration n n' c = c • n := by
  simp [realizeFiltration, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), MetricCone.box_zero_right]

theorem signed_basis_two_nonnegative_terms (g : PrimePowerFinitaryAut p j) (a b : ℝ≥0) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g 0)) ⊞₂ b • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g 1)) := by
  unfold assembledFiltration
  rw [convolution_eq_box_of_support_pair zero_ne_one (fun i hi ↦ ?_)
    (fun i hi ↦ by rw [notMem_support_iff.1 hi]; simp [realizeFiltration])]
  · simp [signed_filtration_of_nonneg, even_basis_block_top_eq_full]
  · contrapose! hi
    simp_all

theorem signed_basis_first_single (g : PrimePowerFinitaryAut p j) (a : ℝ≥0) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single 0 (a : ℝ)) = a • kernelPartitionFiltration W (evalEvenResidueVector (basisImage g 0)) := by
  simpa using signed_basis_two_nonnegative_terms (W := W) g a 0

theorem signed_basis_neg_single_eq_complement (g : PrimePowerFinitaryAut p j) (i : ℕ) :
    assembledFiltration W evenIndexEmbedding g (Finsupp.single i (-1)) = (transformedCoordinateBlock evenIndexEmbedding g i).negateInput W := by
  simp [assembledFiltration, finsetBoxFold, realizeFiltration, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end LiftBasisCoordinates

theorem IsEventuallyShearMatched.stepBoxUnion_mem_sublattice {G : PrimePowerFiltration W j} {g : PrimePowerFinitaryAut p j} {β} {u : W.M.F} (hu : IsEventuallyShearMatched G g β u) : u ∈ shearMatchedClosure G g :=
  subset_closure ⟨β, hu⟩

end Shukta.DigitFiltrations
end
end
end
end
