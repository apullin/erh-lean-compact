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
  {z z' : OnePoint (ZMod p) → M.F} {s : OnePoint (ZMod p)}
theorem fiber_congr_on_finset (h : ∀ v ∈ C, z v = z' v) : realPlaceFourierKernel p C z s = realPlaceFourierKernel p C z' s :=
  projective_conv_congr_nodes p _ _ _ _ (Finset.forall_mem_map.2 fun v statusFlagWeight ↦ by simp only [invFun_prime_field_point_apply, h v statusFlagWeight])
theorem sum_pairings_le_plane_pairing u : ∑ v ∈ C, conePairing u (z v) ≤ conePairing u (realPlaceFourierKernel p C z s) := by
  simpa [cone_pairing_comm u, invFun_prime_field_point_apply, realPlaceFourierKernel] using
    sum_pairing_le_projective_conv p (C.map (primePointEmbedding p)) (fun w ↦ z (Function.invFun (primePointEmbedding p) w)) (primePointEmbedding p s) u
/-- Compatible terms remain compatible after projective convolution, and inserting individual nonnegative shifts adds their sum to the result. -/
private theorem plane_convolution_variable_shifts {n n' : M.F} (hn : ValuedFiltration.IsOppositeFiltration n n') (hk : ∀ v ∈ C, MetricCone.FlatLocus n n' (z v))
    (b : OnePoint (ZMod p) → ℝ≥0) : MetricCone.FlatLocus n n' (realPlaceFourierKernel p C z s) ∧
      realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ b v • n) s = realPlaceFourierKernel p C z s ⊞₂ (∑ v ∈ C, b v) • n := by
  have hk' : ∀ w ∈ C.map (primePointEmbedding p), ValuedFiltration.IsSplitAlongFiltration n n' (z (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w)) :=
    Finset.forall_mem_map.2 fun v statusFlagWeight ↦ by rw [invFun_prime_field_point_apply]; exact hn.is_split_along_iff_flat_locus.2 (hk v statusFlagWeight)
  have e := projective_conv_box_smul_common p _ _ (primePointEmbedding p s) hn hk' fun w ↦ b (Function.invFun (primePointEmbedding (K := PrimeFieldClosure p) p) w)
  simp only [Finset.sum_map, invFun_prime_field_point_apply] at e
  exact ⟨hn.is_split_along_iff_flat_locus.1 (compatible_projective_conv p _ _ _ hn hk'), e⟩
open Classical in
theorem plane_convolution_shift {n n' : M.F} (hn : n ⊞₂ n' = 0) (hk : ∀ v ∈ C, MetricCone.FlatLocus n n' (z v)) :
    MetricCone.FlatLocus n n' (realPlaceFourierKernel p C z s) ∧
      ∀ a ∈ C, realPlaceFourierKernel p C (fun v ↦ if v = a then z v ⊞₂ n else z v) s = realPlaceFourierKernel p C z s ⊞₂ n := by
  refine ⟨(plane_convolution_variable_shifts hn hk 0).1, fun a ha ↦ ?_⟩
  have e := (plane_convolution_variable_shifts (s := s) hn hk fun v ↦ if v = a then 1 else 0).2
  rw [Finset.sum_ite_eq', ite_eq_left ha, one_smul] at e; rw [← e]
  exact fiber_congr_on_finset fun v _ ↦ by split_ifs <;> simp [box_zero_right]
theorem fiber_box_smul_opposite {P : Set M.F} (hP : IsBoxCone P) {x : OnePoint (ZMod p) → M.F}
    {φ : OnePoint (ZMod p) → M.F → ℝ} (hz : ∀ v ∈ C, z v ∈ P) (hx : ∀ v, IsConvolutionModel P (x v) (φ v))
    {y} (hy : IsConvolutionModel P y fun u ↦ ∑ v ∈ C, φ v u) :
    realPlaceFourierKernel p C (fun v ↦ z v ⊞₂ x v) s = realPlaceFourierKernel p C z s ⊞₂ y := by
  classical
  have key : ∀ T ⊆ C, ∃ w, IsConvolutionModel P w (fun u ↦ ∑ v ∈ T, φ v u) ∧
      realPlaceFourierKernel p C (fun v ↦ if v ∈ T then z v ⊞₂ x v else z v) s = realPlaceFourierKernel p C z s ⊞₂ w := by
    intro T; induction T using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, (IsConvolutionModel.inducedConstruction hP).congr fun u _ ↦ by simp, by simp [box_zero_right]⟩
    | insert a T ha ih =>
      intro hT; obtain ⟨w, hw, e⟩ := ih ((Finset.subset_insert a T).trans hT)
      obtain ⟨realizationWitness, o, k⟩ := (hx a).exists_extension_with_compatible_pair
      have st := (plane_convolution_shift (s := s) (z := fun v ↦ if v ∈ T then z v ⊞₂ x v else z v) o
        fun v statusFlagWeight ↦ k _ (by split_ifs; exacts [hP.box _ (hz v statusFlagWeight) _ (hx v).mem, hz v statusFlagWeight])).2 a
        (hT (Finset.mem_insert_self a T))
      rw [e, FlatLocus.box_assoc_on_compatible_points o (plane_convolution_shift o fun v statusFlagWeight ↦ k _ (hz v statusFlagWeight)).1 (k _ hw.mem), ← fiber_congr_on_finset] at st
      · exact ⟨w ⊞₂ x a, (hw.box hP (hx a)).congr fun u _ ↦ by rw [Finset.sum_insert ha, add_comm],
          st⟩
      · intro v _; by_cases hva : v = a <;> simp [hva, ha]
  obtain ⟨w, hw, e⟩ := key C subset_rfl
  rw [← IsConvolutionModel.eq_of_same_limit_data hw hy fun _ _ ↦ rfl, ← e]; exact fiber_congr_on_finset fun v statusFlagWeight ↦ by rw [ite_eq_left statusFlagWeight]
end Shukta.DigitFiltrations.CoordinateShears
end
open Filter

open scoped NNReal BigOperators

noncomputable section

namespace Shukta.DigitFiltrations.CoordinateShears

open MetricCone CompleteCAT0Space

variable {p : ℕ} [Fact p.Prime] {W : PrimeFiberFilteredSystem p} {j : ℕ} {g g' : PrimePowerFinitaryAut p j} {d : ℕ} {β β' : ℕ →₀ ℝ}
    {u u' : W.M.F}

/-- The shear compatibility condition is equivalent to finite support off odd coordinates, even block compatibility, and invariance after adjoining the odd model. -/
theorem shear_compatible_iff_explicit : IsShearCompatible d g β u ↔ HasSupportOffOddCoordinates p j u ∧
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))) (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) u ∧
    ∀ σ, IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂ assembledFiltration
        W oddIndexEmbedding g β := by
  have hFE : (DigitBlock.replicatedSupport (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)).top W = kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
    rw [DigitBlock.partition_filtration_eq_box_complement]; exact one_smul _ _
  unfold IsShearCompatible
  rw [hFE, (partition_and_support_complement_opposite _).is_split_along_iff_flat_locus]
  simp only [prime_power_range_shear_iff]

theorem exists_common_support_off_odd {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, HasSupportOffOddCoordinates p j (z i)) :
    ∃ I, (∀ i ∈ s, IsFixedOffCoordinates I (z i)) ∧ ∀ l, digitCoordinate (p ^ (j + 1)) (oddIndexEmbedding l) ∉ I := by
  classical
  choose! I hI hO using h
  refine ⟨s.biUnion I, fun i hi ↦ (hI i hi).mono (Finset.subset_biUnion_of_mem I hi),
      fun l hl ↦ ?_⟩
  obtain ⟨i, hi, hl⟩ := Finset.mem_biUnion.1 hl
  exact hO i hi l hl

open Finset in
omit [Fact p.Prime] in
theorem eventually_aut_and_coeffs_supported (g : PrimePowerFinitaryAut p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d ∧ β.support ⊆ range d := by
  refine (finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and ((eventually_ge_atTop (β.support.sup id + 1)).mono ?_)
  intro d hd l hl
  exact mem_range.2 (lt_of_le_of_lt (le_sup (f := id) hl) (Nat.lt_of_succ_le hd))

private theorem even_coordinate_outside_odd_range q d l : digitCoordinate q (evenIndexEmbedding l) ∉ prefixDigitCoordinates q oddIndexEmbedding d := fun hl ↦ by
  obtain ⟨l', -, e⟩ := mem_coordinate_range_iff.1 hl
  exact even_index_ne_odd_index l l' (digit_coordinate_eq_iff_copy_eq.1 e).symm

open Finset in
theorem shear_compatible_smul_basis_change (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ range d) (hg' : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g' d)
    (hu : IsShearCompatible d g β u) :
    IsShearCompatible d (g' * g) β (asymptoticSlope _ evenIndexEmbedding g' • u) := by
  have hResidueModulusGeTwo := two_le_residue_prime p j
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := shear_compatible_iff_explicit.1 hu
  have hBasisRenamingSupported := finitary_renaming_on_prefix_support evenIndexEmbedding hResidueModulusGeTwo hg'
  have hOddActionFixesFiltration := basis_renaming_fixes_away hI hO g'
  have hEvenActionFixesOddModel : asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g' • assembledFiltration W oddIndexEmbedding (g' * g) β = assembledFiltration W oddIndexEmbedding (g' * g) β := by
    rw [← smul_signed_basis_filtration]
    exact basis_renaming_fixes_away ((signed_basis_filtration_supported hg hβ).renaming (finitary_renaming_on_prefix_support oddIndexEmbedding hResidueModulusGeTwo hg'))
        (even_coordinate_outside_odd_range _ d) g'
  have key : asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g' • u ⊞₂ assembledFiltration W oddIndexEmbedding (g' * g) β =
      (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g' * asymptoticSlope (p ^ (j + 1)) oddIndexEmbedding g') • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) := by
    rw [mul_smul, smul_box_eq (asymptoticSlope (p ^ (j + 1)) oddIndexEmbedding g'), hOddActionFixesFiltration, smul_signed_basis_filtration, smul_box_eq, hEvenActionFixesOddModel]
  obtain ⟨e1, e2⟩ := rename_preserves_coordinate_opposites (W := W) hBasisRenamingSupported
  refine shear_compatible_iff_explicit.2 ⟨⟨I ∪ prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d,
    (hI.mono subset_union_left).renaming (hBasisRenamingSupported.mono subset_union_right),
    fun l hl ↦ (mem_union.1 hl).elim (hO l) (odd_coord_not_mem_even_range d l)⟩, ?_, fun σ hσ ↦ ?_⟩
  · show conePairing _ _ + conePairing _ _ = 0
    rw [← e1, ← e2, pairing_smul_eq, pairing_smul_eq]
    exact hp
  · rw [key, ← mul_smul, IsCoordinateShear.shear_commutes_with_diag_basis_change hResidueModulusGeTwo hσ hg', mul_smul, hs σ hσ]

variable [W.IsDense]

theorem off_odd_mem_odd_basis_compatible (h : HasSupportOffOddCoordinates p j u) (g : PrimePowerFinitaryAut p j) : u ∈ IsWeightStable W oddIndexEmbedding g := by
  obtain ⟨I, hI, hO⟩ := h
  exact mem_basis_compatible_of_away hI hO g

theorem compatible_of_disjoint_coordinate_support {I J : Finset RichIndex} (h : IsFixedOffCoordinates I u) (hd : Disjoint J I) :
    MetricCone.FlatLocus (kernelPartitionFiltration W (restrictDigitCoordinates J)) (digitSupportComplement W J) u := by
  have pairwise_split := fun t ↦ away_subspace_compatible_support_pair (IsFixedOffCoordinates.complCoordPartition h hd t)
  exact (partition_and_support_complement_opposite J).is_split_along_iff_flat_locus.1 pairwise_split

theorem shear_compatible_of_even_support (h : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) u)
    (fix : ∀ σ, IsCoordinateShear (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ assembledFiltration W oddIndexEmbedding g β) = u ⊞₂
        assembledFiltration W oddIndexEmbedding g β) :
    IsShearCompatible d g β u :=
  ⟨⟨_, h, fun l ↦ odd_coord_not_mem_even_range d l⟩, IsFixedOffCoordinates.pairwise_split h, fun σ hσ ↦ fix σ (prime_power_range_shear_iff.1 hσ)⟩

open Finset Finsupp in
/-- Pairing a shear compatible filtration with the even basis sum is at most the sum of its signed coefficients times the common mass. -/
theorem shear_pairing_le_coefficient_mass {x : PrimePowerFiltration W (j + 1)} {m : ℝ} (hx : IsConstantMassDigitFiltration x m) (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d)
    (hβ : β.support ⊆ range d) (hu : IsShearCompatible d g β u) :
    conePairing (V evenIndexEmbedding x 1 (range d)) u ≤ (β.sum fun _ b ↦ b) * m := by
  obtain ⟨⟨I, hShearFiltrationSupported, hSupportAvoidsOdd⟩, hEvenBlockCompatible, hSubgradBound⟩ := shear_compatible_iff_explicit.1 hu
  have hq := two_le_residue_prime p j
  have : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  obtain ⟨σ, hσ⟩ := exists_coordinate_shear hq (range d)
  set T := assembledFiltration W oddIndexEmbedding g β with hTransportTermDef
  set evenBasisFiltrationSum := V evenIndexEmbedding x 1 (range d)
  set oddBasisFiltrationSum := V oddIndexEmbedding x 1 (range d)
  set PositiveSubspaceTerm := kernelPartitionFiltration W (restrictDigitCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))
  have hPreservedCondition : box PositiveSubspaceTerm (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) = 0 := partition_and_support_complement_opposite _
  have hdisj : Disjoint (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) (prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d) := even_odd_coordinate_ranges_disjoint d d
  have h1 : finitaryLinearAutomorphismGroup.HasFiniteSupportBound (1 : PrimePowerFinitaryAut p j) d := ⟨fun _ _ ↦ rfl, fun l hl ↦
    support_single_subset.trans (singleton_subset_iff.2 (mem_range.2 hl))⟩
  have hFactoredInputIndep : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) evenBasisFiltrationSum := basis_range_filtration_sum_supported hx.is_equivariant_replication_family.eqv h1
  have hOddBasisSumSupported : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d) oddBasisFiltrationSum := basis_range_filtration_sum_supported hx.is_equivariant_replication_family.eqv h1
  have hT : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d) T := signed_basis_filtration_supported hg hβ
  have hBoxEvenBlockCompatible := hEvenBlockCompatible.box hPreservedCondition (compatible_of_disjoint_coordinate_support hT hdisj)
  have s1 : conePairing evenBasisFiltrationSum u ≤ conePairing evenBasisFiltrationSum (box u T) := by
    have := pairing_sum_le_pairing_box evenBasisFiltrationSum u T
    linarith [pairing_eq_zero_of_disjoint_support hdisj (basis_filtration_sum_nonnegative hx.is_equivariant_replication_family) hFactoredInputIndep hT]
  have s2 : conePairing evenBasisFiltrationSum (box u T) = conePairing (σ • evenBasisFiltrationSum) (box u T) := by
    rw [← pairing_smul_eq σ evenBasisFiltrationSum (box u T), hSubgradBound σ hσ]
  have hInstantiatedEstimate : conePairing (box u T) (σ • evenBasisFiltrationSum) + conePairing (box u T) PositiveSubspaceTerm ≤
      conePairing (box u T) (box oddBasisFiltrationSum PositiveSubspaceTerm) := by
    rw [← shear_even_sum_box_full_eq_odd hx hσ]; exact pairing_sum_le_pairing_box _ _ _
  have hPairingComparisonFormula :=
    FlatLocus.pairing_sum_le_pairing_box hPreservedCondition (compatible_of_disjoint_coordinate_support hOddBasisSumSupported hdisj) hBoxEvenBlockCompatible
  have hOddBasisSumChange : oddBasisFiltrationSum = V oddIndexEmbedding x g (range d) := basis_sum_eq_identity_of_supported_aut hx hg
  have hConvolutionClosed : box T (assembledFiltration W oddIndexEmbedding g (-β)) = 0 := by
    rw [hTransportTermDef, ← signed_basis_filtration_add, add_neg_cancel, signed_basis_filtration_zero]
  have hOddModelOppositeCompatible : ∀ z ∈ IsWeightStable W oddIndexEmbedding g, MetricCone.FlatLocus T (assembledFiltration W oddIndexEmbedding g (-β)) z := fun z hz ↦ by
    unfold MetricCone.FlatLocus
    rw [(signed_basis_has_sum_pairing_model oddIndexEmbedding g β).cone_pairing_eq_joint_moment z hz, (signed_basis_has_sum_pairing_model oddIndexEmbedding g (-β)).cone_pairing_eq_joint_moment z hz]
    simp [sum, support_neg, sum_neg_distrib]
  have hPairingDecomposition : conePairing oddBasisFiltrationSum (box u T) = conePairing oddBasisFiltrationSum u + conePairing oddBasisFiltrationSum T :=
    FlatLocus.pairing_sum_le_pairing_box hConvolutionClosed (hOddModelOppositeCompatible u (mem_basis_compatible_of_away hShearFiltrationSupported hSupportAvoidsOdd g)) (hOddModelOppositeCompatible oddBasisFiltrationSum (hOddBasisSumChange ▸ basis_filtration_sum_mem_compatible hx.is_equivariant_replication_family.eqv))
  have hPairingOrBasisIdentity : conePairing oddBasisFiltrationSum u = 0 := pairing_eq_zero_of_disjoint_support (initial_coordinate_supports_disjoint hSupportAvoidsOdd d).symm (basis_filtration_sum_nonnegative hx.is_equivariant_replication_family) hOddBasisSumSupported hShearFiltrationSupported
  have hModelPairingBound : conePairing oddBasisFiltrationSum T = (β.sum fun _ b ↦ b) * m := by rw [hOddBasisSumChange]; exact basis_sum_pairing_signed_model hx hβ
  rw [cone_pairing_comm (box u T) oddBasisFiltrationSum] at hPairingComparisonFormula
  rw [cone_pairing_comm (box u T) (σ • evenBasisFiltrationSum)] at hInstantiatedEstimate
  linarith

open Finset in
/-- Convolution combines shear compatible filtrations by adding coefficients, and pairing equality is preserved when both factors attain it. -/
theorem shear_compatible_box (hu : IsShearCompatible d g β u) (hu' : IsShearCompatible d g β' u') : IsShearCompatible d g (β + β') (u ⊞₂ u') := by
  have hFirstModelCompatible := off_odd_mem_odd_basis_compatible hu.1 g
  have hSecondModelCompatible := off_odd_mem_odd_basis_compatible hu'.1 g
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := shear_compatible_iff_explicit.1 hu
  obtain ⟨⟨I', hI', hSecondSupportAvoidance⟩, hp', hs'⟩ := shear_compatible_iff_explicit.1 hu'
  refine shear_compatible_iff_explicit.2 ⟨⟨I ∪ I', (fixed_off_is_closed_cone _).1.box _ (hI.mono subset_union_left) _
    (hI'.mono subset_union_right), fun l hl ↦ (mem_union.1 hl).elim (hO l) (hSecondSupportAvoidance l)⟩,
    hp.box (partition_and_support_complement_opposite _) hp', fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_add, ← IsConvolutionModel.box_interchange_of_pairing_representers basis_compatible_set_is_cone (signed_basis_has_sum_pairing_model oddIndexEmbedding g β) (signed_basis_has_sum_pairing_model oddIndexEmbedding g β') hFirstModelCompatible hSecondModelCompatible,
    smul_box_eq, hs σ hσ, hs' σ hσ]

theorem shear_compatible_nnreal_smul (hu : IsShearCompatible d g β u) (c : ℝ≥0) : IsShearCompatible d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, hI, hO⟩, hp, hs⟩ := shear_compatible_iff_explicit.1 hu
  refine shear_compatible_iff_explicit.2 ⟨⟨I, fun σ I' hσ hd ↦ by rw [smul_comm, hI σ I' hσ hd], hO⟩, hp.smul c,
      fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_smul, ← smul_box_distrib, smul_comm, hs σ hσ]

open Finset in
private theorem uniform_average_weights_nonneg_sum_one (N : ℕ) :
    (∀ i ∈ range (N + 1), (0 : ℝ) ≤ (fun _ ↦ 1 / (N + 1 : ℝ)) i) ∧
    ∑ i ∈ range (N + 1), (fun _ ↦ 1 / (N + 1 : ℝ)) i = 1 :=
  ⟨fun _ _ ↦ by positivity, by
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp⟩

omit [W.IsDense] in
private theorem finite_average_congr_prefix {u v : ℕ → W.M.F} {N} (h : ∀ i ≤ N, u i = v i) : localSubspaceOrderHom u N = localSubspaceOrderHom v N :=
  dist_le_zero.1 <|
    (dist_barycenters_le_weighted_sum _ _ u (uniform_average_weights_nonneg_sum_one N).1 (uniform_average_weights_nonneg_sum_one N).2 v).trans_eq <|
    Finset.sum_eq_zero fun i hi ↦ by
      rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self, mul_zero]

theorem shear_compatible_finite_average {z : ℕ → W.M.F} {N} (off : ∀ i, HasSupportOffOddCoordinates p j (z i))
    (hz : ∀ i ≤ N, IsShearCompatible d g β (z i)) :
    IsShearCompatible d g β (localSubspaceOrderHom z N) := by
  obtain ⟨I, hI, hO⟩ := exists_common_support_off_odd (s := Finset.range (N + 1)) fun i _ ↦ off i
  obtain ⟨h0, h1⟩ := uniform_average_weights_nonneg_sum_one N
  refine shear_compatible_iff_explicit.2 ⟨⟨I, weighted_barycenter_mem _ _ _ h0 h1 ((fixed_off_is_closed_cone I).1.is_nonempty_closed_geodesic_convex (fixed_off_is_closed_cone I).2) hI, hO⟩,
    weighted_barycenter_mem _ _ _ h0 h1 (closed_geodesic_convex_flat_locus (partition_and_support_complement_opposite (W := W) _)) fun i hi ↦
      (shear_compatible_iff_explicit.1 (hz i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).2.1, fun σ hσ ↦ ?_⟩
  rw [(signed_basis_has_sum_pairing_model oddIndexEmbedding g β).barycenter_box_representing_vector (fun i ↦ off_odd_mem_odd_basis_compatible (off i) g),
    map_uniform_barycenter_of_isometry (f := (σ • ·)) (K := {y | MetricCone.FlatLocus 0 0 y}) (closed_geodesic_convex_flat_locus (box_zero_right 0))
      (fun x _ y _ ↦ dist_smul σ x y) (fun _ ↦ by simp [MetricCone.FlatLocus]) N]
  exact finite_average_congr_prefix fun i hi ↦ (shear_compatible_iff_explicit.1 (hz i hi)).2.2 σ hσ

/-- The signed model of the sum of coefficient vectors realizes the sum of the individual pairing functions. -/
theorem sum_signed_models_has_pairing {τ : Type} ι (g : PrimePowerFinitaryAut p j) C (β : τ → ℕ →₀ ℝ) :
    IsConvolutionModel (IsWeightStable W ι g) (assembledFiltration W ι g (∑ v ∈ C, β v))
      fun z ↦ ∑ v ∈ C, (β v).sum fun l b ↦ b * conePairing z ((transformedCoordinateBlock ι g l).top W) :=
  (signed_basis_has_sum_pairing_model ι g _).congr fun _ _ ↦
    (Finsupp.sum_finsetSum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)).symm

/-- Projective convolution preserves shear compatibility with coefficient vector equal to the sum of the participating coefficient vectors. -/
theorem shear_compatible_plane_convolution {C} {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsShearCompatible d g (β v) (z v)) (s) : IsShearCompatible d g (∑ v ∈ C, β v) (realPlaceFourierKernel p C z s) := by
  obtain ⟨I, hI, hO⟩ := exists_common_support_off_odd (p := p) (j := j) (s := C) (z := z)
    fun v hv ↦ (hz v hv).1
  refine shear_compatible_iff_explicit.2 ⟨⟨I, ?_, hO⟩, ?_, ?_⟩
  · intro σ I' hσ hd
    exact (smul_fiber_eq_fiber_smul (W := W) σ C z s).trans
      (fiber_congr_on_finset fun v hv ↦ hI v hv σ I' hσ hd)
  · exact (plane_convolution_shift (M := W.M) (C := C) (z := z) (s := s)
      (partition_and_support_complement_opposite _) fun v hv ↦
        (shear_compatible_iff_explicit.1 (hz v hv)).2.1).1
  · intro σ hσ
    let shifted : OnePoint (ZMod p) → W.M.F := fun v ↦ z v ⊞₂ assembledFiltration W oddIndexEmbedding g (β v)
    have hShift :=
      fiber_box_smul_opposite (M := W.M) (C := C) (z := z) (s := s)
        (basis_compatible_set_is_cone (W := W) (ι := oddIndexEmbedding) (g := g))
        (fun v hv ↦ off_odd_mem_odd_basis_compatible (hz v hv).1 g)
        (fun v ↦ signed_basis_has_sum_pairing_model oddIndexEmbedding g (β v))
        (sum_signed_models_has_pairing oddIndexEmbedding g C β)
    calc
      _ = σ • realPlaceFourierKernel p C shifted s := congrArg (fun y : W.M.F ↦ σ • y) hShift.symm
      _ = realPlaceFourierKernel p C (fun v ↦ σ • shifted v) s :=
        smul_fiber_eq_fiber_smul (W := W) σ C shifted s
      _ = realPlaceFourierKernel p C shifted s :=
        fiber_congr_on_finset fun v hv ↦ (shear_compatible_iff_explicit.1 (hz v hv)).2.2 σ hσ
      _ = _ := hShift

theorem shear_compatible_zero_of_off_residue (h : HasSupportOffResidueCoordinates p j u) : IsShearCompatible d g 0 u := by
  obtain ⟨I, hI, hO⟩ := h
  refine shear_compatible_iff_explicit.2 ⟨⟨I, hI, fun l ↦ hO _⟩, compatible_of_disjoint_coordinate_support hI (initial_coordinate_supports_disjoint (fun l ↦ hO _) d).symm,
      fun σ hσ ↦ ?_⟩
  rw [signed_basis_filtration_zero, box_zero_right]
  refine hI σ _ hσ.1 (Finset.disjoint_left.2 fun n hn hb ↦ ?_)
  obtain ⟨l, -, e | e⟩ := mem_both_coords_iff.1 hb <;> exact hO _ (e ▸ hn)

private theorem transformed_even_odd_pair_uniform (g : PrimePowerFinitaryAut p j) i : IsLocallyUniform (commonRefinement (transformedBasisCoordinate evenIndexEmbedding g i) (transformedBasisCoordinate oddIndexEmbedding g i)) := by
  have hResidueModulusGeTwo := two_le_residue_prime p j
  obtain ⟨d, hg, hi⟩ := ((finitaryLinearAutomorphismGroup.eventually_has_finite_support_bound g).and (eventually_gt_atTop i)).exists
  have hs := hg.2 i hi
  let e : Fin 2 ↪ ℕ := ⟨![evenIndexEmbedding i, oddIndexEmbedding i], fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (even_index_ne_odd_index i i) | exact absurd hab.symm (even_index_ne_odd_index i i)⟩
  have U :=
    uniform_pair_of_uniform_frame (E := fun α ↦ tensorFunctional (p ^ (j + 1)) (e α)) (uniform_of_distinct_digit_coordinates hResidueModulusGeTwo e)
      (a := 0) (b := 1) (by decide)
  have key : commonRefinement (transformedBasisCoordinate evenIndexEmbedding g i) (transformedBasisCoordinate oddIndexEmbedding g i) = renameDigits (asymptoticSlope (p ^ (j + 1)) evenIndexEmbedding g * asymptoticSlope (p ^ (j + 1)) oddIndexEmbedding g)
      (commonRefinement (tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding i)) (tensorFunctional (p ^ (j + 1)) (oddIndexEmbedding i))) := by
    rw [rename_digits_mul]
    show commonRefinement _ _ = commonRefinement (renameDigits _ (renameDigits _ (tensorFunctional (p ^ (j + 1)) (evenIndexEmbedding i))))
        (renameDigits _ (renameDigits _ (tensorFunctional (p ^ (j + 1)) (oddIndexEmbedding i))))
    rw [rename_coord_eq_self_off_support (finitary_renaming_on_prefix_support oddIndexEmbedding hResidueModulusGeTwo hg) (even_coordinate_outside_odd_range _ d i), basis_renaming_apply_coordinate
        hResidueModulusGeTwo, basis_renaming_apply_coordinate hResidueModulusGeTwo,
      Renaming.rename_eq_of_disjoint_support (finitary_renaming_on_prefix_support evenIndexEmbedding hResidueModulusGeTwo hg) (even_odd_coordinate_ranges_disjoint d d) (digit_linear_form_depends_on_prefix oddIndexEmbedding hs)]
  rw [key]
  exact IsLocallyUniform.renameDigits U _

theorem shear_compatible_single_coordinate (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) {i} (hi : i < d) {x : PrimePowerFiltration W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E ↦ ϱ • kernelPartitionFiltration W E) : IsShearCompatible d g (Finsupp.single i ϱ) (x (transformedBasisCoordinate evenIndexEmbedding g i)) := by
  have hs := hg.2 i hi
  have hEvenBasisCoordinateUniform := transformed_basis_coordinate_uniform evenIndexEmbedding g i
  refine shear_compatible_of_even_support (IsFixedOverVariable.fixed_off_of_depends_on (fun σ hσ ↦ by rw [hx σ _ hEvenBasisCoordinateUniform, hσ]) (digit_linear_form_depends_on_prefix evenIndexEmbedding hs))
      fun σ hσ ↦ ?_
  rw [signed_basis_single_nonnegative, smul_box_eq, hx σ _ hEvenBasisCoordinateUniform, smul_comm, smul_partitionFiltration σ (transformed_basis_coordinate_uniform oddIndexEmbedding g i).1,
      IsCoordinateShear.shear_even_vector_eval hσ hs,
    IsCoordinateShear.shear_odd_vector_eval_eq_self hσ hs]
  exact hle _ _ (transformed_even_odd_pair_uniform g i)

open Finsupp in
private theorem shear_compatible_nonnegative_model {g : PrimePowerFinitaryAut p j} {d : ℕ} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (γ : ℕ → ℝ≥0)
    (s : Finset ℕ)
    (hs : s ⊆ Finset.range d) :
    IsShearCompatible d g (∑ l ∈ s, single l (γ l : ℝ))
        (assembledFiltration W evenIndexEmbedding g (∑ l ∈ s, single l (γ l : ℝ))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, signed_basis_filtration_zero]
    exact shear_compatible_zero_of_off_residue ⟨∅, fun σ _ _ _ ↦ digit_smul_zero σ, fun _ ↦ Finset.notMem_empty _⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, signed_basis_filtration_add]
    refine shear_compatible_box ?_ (ih ((Finset.subset_insert a s).trans hs))
    have one := shear_compatible_single_coordinate hg (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))) (x := kernelPartitionFiltration W)
      (partitionFiltration_equivariant (W := W)) (ϱ := 1) (by simpa only [one_smul] using partitionFiltration_le_self (W := W))
    have := shear_compatible_nnreal_smul one (γ a)
    rw [signed_basis_single_nonnegative]
    simpa only [smul_single, NNReal.coe_one, smul_eq_mul, mul_one] using this

open DigitBlock in
private theorem shear_compatible_negative_range_model {g : PrimePowerFinitaryAut p j} {d} (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) :
    IsShearCompatible d g (∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ))
        (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
  have hl : IsFixedOffCoordinates (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d) (digitSupportComplement W (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d)) := by
    simpa [IsFinitelySupportedSubspace, replicatedSupport, negateInput] using
        (finitely_supported_top (W := W) (replicatedSupport (prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d))).2
  refine shear_compatible_of_even_support hl fun σ hσ ↦ ?_
  rw [(signed_basis_range_ones_and_neg_ones hg).2, ← complement_union_eq_box_of_disjoint (even_odd_coordinate_ranges_disjoint d d)]
  exact (rename_preserves_coordinate_opposites (W := W) (I := prefixDigitCoordinates (p ^ (j + 1)) evenIndexEmbedding d ∪ prefixDigitCoordinates (p ^ (j + 1)) oddIndexEmbedding d) hσ.1).2

theorem signed_basis_model_shear_compatible (hg : finitaryLinearAutomorphismGroup.HasFiniteSupportBound g d) (hβ : β.support ⊆ Finset.range d) : IsShearCompatible d g β
    (assembledFiltration W evenIndexEmbedding g β) := by
  classical
  set c : ℝ := ∑ l ∈ Finset.range d, |β l| with hc
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l ((β l + c).toNNReal : ℝ) +
      ((c.toNNReal : ℝ≥0) : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1 : ℝ) := by
    ext l
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hl : l < d
    · have : |β l| ≤ c := Finset.single_le_sum (f := fun l ↦ |β l|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 hl)
      rw [ite_eq_left hl, ite_eq_left hl, Real.coe_toNNReal _ (by linarith [neg_abs_le (β l)]),
          Real.coe_toNNReal _ c0]
      ring
    · rw [ite_eq_right hl, ite_eq_right hl, mul_zero, add_zero]
      exact Finsupp.notMem_support_iff.1 fun hm ↦ hl (Finset.mem_range.1 (hβ hm))
  rw [split, signed_basis_filtration_add, signed_basis_filtration_smul, (signed_basis_range_ones_and_neg_ones hg).2]
  exact shear_compatible_box (shear_compatible_nonnegative_model hg _ _ subset_rfl) (shear_compatible_nnreal_smul (shear_compatible_negative_range_model hg) _)

end Shukta.DigitFiltrations.CoordinateShears
end
end
end
