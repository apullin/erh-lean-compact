module

public import DigitFiltration.Shears.CarrylessComparison
import DigitFiltration.Shears.CompatibilityCalculus

/-! Shows that relative embeddings preserve distances, pairings, and projective convolutions on the closure of shear-matched filtrations. -/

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
  have low : conePairing (baseFiltrationAtDepth G d) u + conePairing (baseFiltrationAtDepth G d) u' ≤ conePairing (baseFiltrationAtDepth G d) (u ⊞₂ u') := by
    exact pairing_sum_le_pairing_box (baseFiltrationAtDepth G d) u u'
  have t := base_pairing_signed_model h hG hg hs
  rw [base_pairing_signed_model h hG hg hβ] at e
  rw [base_pairing_signed_model h hG hg hβ'] at e'
  rw [t, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at up ⊢
  exact ⟨P, by linarith, by linarith⟩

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
  have hs : (single i (ϱ : ℝ)).support ⊆ range d :=
    support_single_subset.trans (singleton_subset_iff.2 (mem_range.2 hi))
  have hEvenBasisCoordinateUniform := transformed_basis_coordinate_uniform evenIndexEmbedding g i
  rw [base_pairing_signed_model h hG hd hs, sum_single_index rfl, ← hip _ hEvenBasisCoordinateUniform, cone_pairing_comm (x (transformedBasisCoordinate evenIndexEmbedding g i))]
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
  have off := fun i ↦ (hu i).exists.choose_spec.1.1
  have ev : ∀ᶠ d in atTop, ∀ i ∈ range (N + 1), IsShearCompatible d g β (u i) ∧ conePairing (baseFiltrationAtDepth G d) (u i) = conePairing (baseFiltrationAtDepth G d) (assembledFiltration W evenIndexEmbedding g β) :=
    (eventually_all_finset _).2 fun i _ ↦ hu i
  filter_upwards [ev, eventually_aut_and_coeffs_supported g β] with d hd ⟨hg, hβ⟩
  have P := shear_compatible_finite_average off fun i hi ↦ (hd i (mem_range.2 (Nat.lt_succ_of_le hi))).1
  refine ⟨P, le_antisymm (base_pairing_le_signed_model h hG hg hβ P) ?_⟩
  have low := (uniform_barycenter_properties u N).1 (baseFiltrationAtDepth G d)
  rw [sum_congr rfl fun i hi ↦ by rw [cone_pairing_comm, (hd i hi).2], sum_const, card_range, nsmul_eq_mul] at low
  push_cast at low
  rw [mul_div_cancel_left₀ _ (by positivity)] at low
  linarith [cone_pairing_comm (assembledFiltration W evenIndexEmbedding g β) (baseFiltrationAtDepth G d), cone_pairing_comm (localSubspaceOrderHom u N) (baseFiltrationAtDepth G d)]

theorem IsEventuallyShearMatched.evaluationFiber {g : PrimePowerFinitaryAut p j} C {β : OnePoint (ZMod p) → ℕ →₀ ℝ}
    {z : OnePoint (ZMod p) → W.M.F} (hz : ∀ v ∈ C, IsEventuallyShearMatched G g (β v) (z v)) (s) :
    IsEventuallyShearMatched G g (∑ v ∈ C, β v) (realPlaceFourierKernel p C z s) := by
  have ev := (eventually_aut_and_coeffs_supported g (∑ v ∈ C, β v)).and ((eventually_all_finset C).2 fun v statusFlagWeight ↦
    (hz v statusFlagWeight).and (eventually_aut_and_coeffs_supported g (β v)))
  filter_upwards [ev] with d ⟨⟨hd, hs⟩, statusFlagWeight⟩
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
  have hO : assembledFiltration W oddIndexEmbedding g β = assembledFiltration W oddIndexEmbedding g' β' := by rw [← hτ g β hg hβ, ← hτ g' β' hg' hβ', e]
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
    fun e ω ω' hz ↦ funext fun l ↦ eval_vector_determined_by_basis_span (by rw [← e]; exact subset_span ⟨l, l.2, rfl⟩) ω ω' hz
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
  have hmem : (u, u') ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hu, hu'⟩
  have hdist : dist (T.gradedTarget.actOnFiltration2 u) (T.gradedTarget.actOnFiltration2 u') = dist u u' :=
    Set.EqOn.closure (f := fun x : W.M.F × W.M.F ↦ dist (T.gradedTarget.actOnFiltration2 x.1) (T.gradedTarget.actOnFiltration2 x.2)) (g := fun x ↦ dist x.1 x.2) hS
      (by have := T.gradedTarget.lipschitz_filtration_morphism.continuous; fun_prop) continuous_dist hmem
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
  have hPointwiseSquaredBound :=
    (eventually_all_finset C).2 fun v statusFlagWeight ↦ eventually_matched_base_pairing h hG (hz v statusFlagWeight)
  filter_upwards [hPointwiseSquaredBound, eventually_matched_base_pairing h hG (IsEventuallyShearMatched.evaluationFiber h hG C hz s)] with d e e'
  rw [e', Finset.sum_congr rfl e, ← Finset.sum_mul, Finsupp.sum_finsetSum_index (fun _ ↦ rfl) fun _ _ _ ↦ rfl]

end Shukta.DigitFiltrations
