module

public import DigitFiltration.Profiles.WeightedLines
public import DigitFiltration.Probability.StabilizerGeometry
public import DigitFiltration.Shears.ConstantMassInvariance

/-! Characterizes shear compatibility by supports and signed coefficients and proves its preservation under ordinary and projective convolution. -/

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
