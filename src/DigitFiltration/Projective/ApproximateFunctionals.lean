module

public import DigitFiltration.Projective.StarNormBounds
import DigitFiltration.Projective.PlanePencils
import DigitFiltration.Projective.PlaneNormLimits
import Filtration.Valued.OppositePairings

/-! Constructs approximate projective functionals from specialized line support and transports them along ranked morphisms. -/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Shukta.DigitFiltrations
open MetricCone CompleteCAT0Space
open PolynomialFiltrations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : RankedSubspaceSystem.{0} K} {a : SubspaceSystemAction (finitaryDigitAutomorphisms p) M} {b : SubspaceSystemAction (finitaryDigitAutomorphisms p) N}
open ProjectiveDigitRealization ProjectivePlaneEnergy
variable [IsAlgClosed K] (hM : M.totalValuation = 1) (X : ProjectiveDigitRealization a)
include hM
/-- Constructs an ε-approximate projective functional from X.specializedShiftedLineSupport for all sufficiently large parameters j and ϱ. -/
theorem exists_approx_proj_functional {ε} (hε : 0 < ε) : ∃ j₀ cutoffThreshold, ∀ j ≥ j₀, ∀ ϱ ≥ cutoffThreshold, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : ApproximateProjectiveFiltration X ε, Φ.H = X.specializedShiftedLineSupport j θ ϱ ∧ (∀ Z, Φ.HasApproximatePairingLowerBound 0 Z) ∧ (∀ Y, Φ.ConstraintTerm ε Y) ∧ Φ.IsEndomorphismStable 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have e₁ := eventually_le_of_continuous_vanishes (E := fun η ↦ 2 * η * radialNorm X.vectorLineSection) (by fun_prop) (by simp) hε
  have e₂ := eventually_le_of_continuous_vanishes (E := fun η ↦ 4 * (p + 1) * η * radialNorm X.vectorLineSection) (by fun_prop)
    (by simp) hε
  have e₃ := eventually_le_of_continuous_vanishes (E := fun η ↦ (p + 1) * (2 * η * radialNorm X.vectorLineSection) +
    p * (2 * η * radialNorm (X.f 0) + η ^ 2) + 2 * ((2 * p + 1) * η) * ((p + 1) * radialNorm X.vectorLineSection +
      p * radialNorm (X.f 0)) + ((2 * p + 1) * η) ^ 2) (by fun_prop) (by simp) hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e₁.and (e₂.and e₃))
  obtain ⟨j₀, hBeyondThreshold⟩ := eventually_atTop.1 ((tendsto_order.1
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp))).2
      (δ / 2) (half_pos hδ))
  obtain ⟨cutoffThreshold, hTailBoundEventually⟩ := eventually_atTop.1
    ((tendsto_order.1 (ValuedFiltration.tendsto_dist_truncate_nat (X.f 0))).2 (δ / 2) (half_pos hδ))
  refine ⟨j₀, cutoffThreshold, fun j hj ϱ hShiftNonneg θ hθ ↦ ?_⟩
  have hF := has_approx_projective_pair_prime_grid hM X j hθ ϱ
  obtain ⟨b₁, b₂, b₃⟩ := hsub ⟨add_pos_of_nonneg_of_pos dist_nonneg
    (div_pos two_pos (pow_pos (one_pos.trans hp) j)), by linarith [hBeyondThreshold j hj, hTailBoundEventually ϱ hShiftNonneg]⟩
  refine ⟨{
    H := specializedLineFiltration X j (primePowerGridCell p X.opposite_pairs j θ ϱ)
    covector_equivariant g v statusFlagWeight := hF.specialized_line_equivariant g statusFlagWeight
    covector_smul_invariant r v hr := specialized_line_smul_eq_of_ne_zero X j _ hr v
    tail A := (truncation_dist_specialized_line_eq X j _ A).trans_le (le_add_of_nonneg_right hε.le)
    norm := by simp [norm_specialized_line_eq_vector_line, hε.le]
    mean := by simp [mean_specialized_line_eq_zero, hε.le]
    pairCompatibility i hi := (hF.pairCompatibility i hi).trans b₁
    basis_pairing_sum_error_le := hF.abs_basis_pairing_sum_sub_le.trans b₁
    proj_plane_conv_norm_sq_le := hF.proj_plane_conv_norm_sq_le.trans (by linarith) }, rfl, fun Z integerNodeProjectiveConv ↦ ?_, fun Y hY ↦ ?_,
    fun N φ hφ n n' hn hk ↦ ?_⟩
  · simpa using hF.sum_pairing_le_pairing integerNodeProjectiveConv
  · linarith [hF.quadraticEnergyBound hY, le_mul_of_one_le_right hε.le
      (one_le_pow₀ (le_add_of_nonneg_right (radial_norm_nonneg _)) : 1 ≤ (1 + radialNorm (Y.f 0 ⊞₂ X.h 0)) ^ 2)]
  · simpa using grid_specialized_line_hom X j θ ϱ φ (hφ Unit) hn hk

/-- Identifies X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ ((p + 1) / 2) • X.V' with a direct evaluation of X.projectivePointFiltration. -/
theorem proj_functional_box_V_eq (j θ ϱ) : X.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p X.opposite_pairs j θ ϱ) := by
  have key := specialized_support_shift_cancel (c := primePowerGridCell p X.opposite_pairs j θ ϱ) j (0 : K) X.plane_filtrations_are_opposite
    (fun s ↦ (X.realizations_compatible_self.plane_parallel_set_contains_point_data s).1) (compatible_with_prime_grid_of_pair X.opposite_pairs j θ ϱ (first_basis_direction_compatible X))
    (compatible_with_prime_grid_of_pair X.opposite_pairs j θ ϱ (first_basis_opposite_direction_compat X)) (1 / 2 : ℝ≥0)
  have projectiveFiberConstruction : (fun s ↦ X.projectivePointFiltration s ⊞₂ (1 / 2 : ℝ≥0) • X.V) = fun s ↦ X.F (shiftedLineRepresentative (e p 0) s) := by
    funext s; rw [shifted_line_first_basis_eq_standard]; exact (X.point_box_half_plane_eq_components s).1
  rwa [projectiveFiberConstruction, mul_one_div] at key

/-- Expresses the swap-action image of the dual projective functional box-summed with V' as a single evaluation. -/
theorem act_swap_proj_functional_box_eq (h : ValuedFiltration.IsOppositeFiltration (X.h 1) (X.f 1)) (j θ ϱ) :
    a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.specializedShiftedLineSupport j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual_isDominated.V') =
      (primeFieldFiltrationSupport X.projectivePointFiltration).gradedJetEvaluation j (0 : K) (primePowerGridCell p h j θ ϱ) := by
  obtain ⟨γ, hinf, hγ⟩ := exists_gl_projective_scaling (neg_ne_zero.2 (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hz : a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.f 0) = X.h 1 := by rw [dual_realization_vector_basis, act_swap_dual_filtration]; rfl
  have hz' : a.actOnFiltration2 (finitaryBasisSwap p 0 1) (X.dual_isDominated.h 0) = X.f 1 := by rw [dual_realization_dual_basis, act_swap_vector_filtration]; rfl
  have h' := hz ▸ hz' ▸ h
  have hc := prime_power_grid_cell_hom (p := p) X.dual_isDominated.opposite_pairs j θ ϱ (a.hom (finitaryBasisSwap p 0 1)) (a.subspaceRank (finitaryBasisSwap p 0 1) Unit) h'
  rw [prime_grid_cell_congr_opposite_pair h h' hz.symm hz'.symm, proj_functional_box_V_eq hM X.dual_isDominated, SubspaceSystemAction.actOnFiltration2,
    specialized_prime_field_support_hom (p := p) _ _ _ _ _ _ _ hc.1 hc.2]
  have projectiveFiberConstruction : (fun s ↦ RankedSubspaceSystem.mapFiltration _ _ (X.dual_isDominated.projectivePointFiltration s)) = fun s ↦ X.projectivePointFiltration (γ • s) :=
    funext (swap_dual_midpoint_eq_neg_point X hinf hγ)
  rw [projectiveFiberConstruction, ← prime_point_zero (K := K) (p := p), specialize_prime_field_support_gl, hγ, mul_zero]
  rfl

open ValuedFiltration in
/-- Pushes an η-approximate projective functional forward along c.inducedRankedMorphism to an ε-approximate one preserving stability. -/
theorem ApproximateProjectiveFiltration.exists_pushforward_proj_functional {ε} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : ApproximateProjectiveFiltration X η) (c : IntegralOppositePair M),
    (∀ g, a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z = c.z ∧ a.actOnFiltration2 (reindexFinitaryAutomorphism p succIndexEmbedding g) c.z' = c.z') →
    (∀ i ≤ 1, IsSplitAlongFiltration c.z c.z' (X.f i) ∧ IsSplitAlongFiltration c.z c.z' (X.h i)) →
    ∃ Φ' : ApproximateProjectiveFiltration X ε, (∀ v, Φ'.H v = c.inducedRankedMorphism.actOnFiltration2 (Φ.H v)) ∧ ∀ δ, Φ.IsEndomorphismStable δ → Φ'.IsEndomorphismStable δ := by
  have e₁ := eventually_le_of_continuous_vanishes (E := fun η ↦ 3 * η) (by fun_prop) (by simp) hε
  have e₂ := eventually_le_of_continuous_vanishes (E := fun η ↦ η + 2 * ((p + 1) * √(2 * η)) *
    ((p + 1) * (radialNorm X.vectorLineSection + η + radialNorm (X.f 0)))) (by fun_prop) (by simp) hε
  obtain ⟨η, ⟨b₁, b₂⟩, hη⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  refine ⟨η, hη, fun Φ c inv pairwise_split ↦ ?_⟩
  have hc : IsInvariantCompatiblePair X c := ⟨inv, pairwise_split⟩
  refine ⟨{
    H := fun v ↦ c.inducedRankedMorphism.actOnFiltration2 (Φ.H v)
    covector_equivariant g v statusFlagWeight := by rw [hc.act_commutes_with_pair_projection, Φ.covector_equivariant g v statusFlagWeight]
    covector_smul_invariant r v hr := by rw [Φ.covector_smul_invariant r v hr]
    tail A := by
      have e := dist_truncate_sq_eq_tail_integral A (c.inducedRankedMorphism.actOnFiltration2 Φ.H₀)
      rw [rank_morphism_filtration_distribution, ← dist_truncate_sq_eq_tail_integral, sq_eq_sq₀ dist_nonneg dist_nonneg] at e
      linarith [Φ.tail A]
    norm := by rw [rank_morphism_filtration_norm]; linarith [Φ.norm]
    mean := by rw [rank_morphism_filtration_mean]; linarith [Φ.mean]
    pairCompatibility i hi := (hc.pairCompatibility Φ i hi).trans (by linarith)
    basis_pairing_sum_error_le := (hc.abs_basis_pairing_sum_sub_le Φ).trans (by linarith)
    proj_plane_conv_norm_sq_le := (hc.proj_plane_conv_norm_sq_le Φ hM).trans (by linarith) }, fun _ ↦ rfl,
    fun δ hs N φ hφ n n' hn hk ↦
      (hs N φ hφ n n' hn hk).trans (project_filtration_along_rank_map c φ (hφ Unit) hn hk _)⟩

end Shukta.DigitFiltrations
